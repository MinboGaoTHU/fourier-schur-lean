import Reference.Recursion.BothPieces
import Reference.Uniformity.BranchBchRate
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.Uniformity.PositiveVariableMiddleDecode
import Reference.RowOperations.LastRow

-- Recursive Compiler Hodge Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A physical unpadded coset map on arbitrary inputs. Both norm
identities hold for arbitrary coefficients, so a signed preparation
can be used in an entangled state with an external label. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Alternating
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open GateBounds (load)
open Control (flat)
open GridFlagAux (turn pack_turn)
open ShuffleLift (slot slot_ket)

def key (t : Sorted n d) : Bits (digitLength n d) := code (Packed.mk t.val)
def entry (x : Word n d) := ket ((SchurCode.code n d).input x)
def images (a : Word n d → ℂ) : Space (packedMiddleWidth n d) :=
  ∑ μ : Sorted n d, ∑ g : Perm n, Coset.fullJ a μ g •
    ket (join (key μ) ((FourierCode.code n).input ⟨Fin.last n,g⟩))

theorem key_injective : Function.Injective (key (n:=n) (d:=d)) := by sorry

theorem entry_norm (a : Word n d → ℂ) :
    ‖∑ i, a i • entry i‖^2 = ∑ i, ‖a i‖^2 := by sorry

theorem images_norm (a : Word n d → ℂ) : ‖images a‖^2 = ∑ i, ‖a i‖^2 := by sorry

theorem element (a : Word n d → ℂ) (μ : Sorted n d) (g : Perm n) :
    ∑ i, a i * Coset.fullJ (delta i) μ g = Coset.fullJ a μ g := by sorry

theorem expand (a : Word n d → ℂ) :
    ∑ i, a i • images (delta i) = images a := by sorry

end FourierSchur.RecursiveCompiler.Alternating

end
end

-- Recursive Compiler Hodge Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical front end on a sorted word prepares the precise
unsigned stabilizer, in the address order consumed by the sign map. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Alternating
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open GateBounds (load)
open EffectiveLibraryBits
variable {f g u : ℕ → ℕ}

def raw (n d q : ℕ) : Box := ⟨cosetFrontWidth n d q,cosetFront n d q⟩

theorem raw_print (hf : Fast f) (hg : Fast g) (hu : Fast u)
    (hn : ∀ i, 2≤f i) (hd : ∀ i, 2≤g i) :
    Printed (fun i => raw (f i) (g i) (u i)) := by sorry

theorem raw_action (hn : 2≤n) (hd : 2≤d) (hq : 0<q) :
    PortAction (raw n d q).2 (entry (n:=n) (d:=d)) (fun x => images (delta x)) (1/(q:ℝ)) := by sorry

def packet (n : ℕ) (p : Perm n) := (FourierCode.code n).input ⟨Fin.last n,p⟩
def unsigned (m : Word n d) :=
  ∑ p : Stab m, Coset.amp (Stab m) • ket (join (code (Packed.mk m)) (packet n p.val))

theorem unsigned_eq (m : Word n d) (hm : Monotone m) :
    images (delta m) = unsigned m := by sorry

theorem sorted_run (hn : 2≤n) (hd : 2≤d) (hq : 0<q) :
    PortAction (raw n d q).2 (fun m : Sorted n d => entry m.val)
      (fun m => unsigned m.val) (1/(q:ℝ)) := by sorry

end FourierSchur.RecursiveCompiler.Alternating

end
end

-- Recursive Compiler Hodge Sign
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The permutation sign is computed on the actual Fourier packet.
No Fourier transform is used by this block. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Alternating
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open MainShort (pulse cap pulse_fit image_pulse)
open EffectiveLibraryBits
open RectShift (front_ket)
variable {f : ℕ → ℕ}

def phase (n : ℕ) : Box := ⟨MainShort.cap n none,pulse n none⟩
theorem phase_print (hf : Fast f) : Printed (fun i => phase (f i)) := by sorry

theorem phase_run (n : ℕ) :
    PortAction (phase n).2 (fun g : Perm n => ket (packet n g))
      (fun g => RectSpec.sign g • ket (packet n g)) 0 := by sorry

def signed (m : Word n d) :=
  ∑ p : Stab m, Coset.amp (Stab m) • RectSpec.sign p.val •
    ket (join (code (Packed.mk m)) (packet n p.val))

def phasePart (n d : ℕ) := leave (digitLength n d) (phase n)

theorem apply_sign (n d : ℕ) :
    PortAction (phasePart n d).2 (fun m : Sorted n d => unsigned m.val)
      (fun m => signed m.val) 0 := by sorry

end FourierSchur.RecursiveCompiler.Alternating

end
end

-- Recursive Compiler Hodge Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary printing, including the inverse, and operator error for the
alternating stabilizer preparation on all sorted keys at once. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Alternating
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open EffectiveLibraryBits
variable {f g u : ℕ → ℕ}

def program (n d q : ℕ) := chain (raw n d q) (phasePart n d)

theorem program_print (hf : Fast f) (hg : Fast g) (hu : Fast u)
    (hn : ∀ i, 2≤f i) (hd : ∀ i, 2≤g i) :
    Printed (fun i => program (f i) (g i) (u i)) := by sorry

theorem program_run (hn : 2≤n) (hd : 2≤d) (hq : 0<q) :
    PortAction (program n d q).2 (fun m : Sorted n d => entry m.val)
      (fun m => signed m.val) (1/(q:ℝ)) := by sorry

end FourierSchur.RecursiveCompiler.Alternating

end
end

-- Recursive Compiler Hodge Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two circuit segments share the same clean workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Alternating
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open InteractionLayerNext (chain_length chain_width)
open MainShort (B)

def price (n d q : ℕ) := 163000000*cosetFrontScale n d q + 25000*n*(B n+1)^3

theorem budget (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    (program n d q).2.length ≤ price n d q ∧
    (program n d q).1 ≤ price n d q := by sorry

end FourierSchur.RecursiveCompiler.Alternating

end
end

-- Recursive Compiler Hodge Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Padding fixes each unused letter separately. There is neither an
extra factorial in the amplitude nor a sign coming from the tail. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Alternating
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open CosetPad (pad perm sorted)

theorem extend_delta (hk : k≤n) (m : Word k v) :
    CosetPad.input hk (delta m) = delta (pad hk m) := by sorry

def alternant (hk : k≤n) (m : Word k v) :=
  ∑ p : Stab m, Coset.amp (Stab m) • RectSpec.sign p.val •
    ket (join (code (Packed.mk (pad hk m))) (packet n (perm hk p.val)))

theorem signed_pad (hk : k≤n) (m : Word k v) (hm : Monotone m) :
    signed (pad hk m) = alternant hk m := by sorry

end FourierSchur.RecursiveCompiler.Alternating

end
end
