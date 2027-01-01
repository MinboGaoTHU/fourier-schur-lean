import FourierSchur.Recursion.BothPieces
import FourierSchur.Uniformity.BranchBchRate
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.Uniformity.PositiveVariableMiddleDecode
import FourierSchur.RowOperations.LastRow

-- Recursive Compiler Hodge Input
section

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

theorem key_injective : Function.Injective (key (n:=n) (d:=d)) := by
  intro x y e
  have t : Packed.mk x.val = Packed.mk y.val := BitCircuit.Encoding.inj e
  exact Subtype.ext (congrArg Packed.data t)

theorem entry_norm (a : Word n d → ℂ) :
    ‖∑ i, a i • entry i‖^2 = ∑ i, ‖a i‖^2 := by
  unfold entry
  rw [← SchurFront.input_expansion,SchurCode.load_norm_sq]

theorem images_norm (a : Word n d → ℂ) : ‖images a‖^2 = ∑ i, ‖a i‖^2 := by
  have h := HodgeLift.norm_sq (turn (flat (digitLength n d) (W n))) key
    key_injective (SchurSlice.src a)
  rw [SchurSlice.norm_sq,SchurCode.load_norm_sq] at h
  simp only [SchurSlice.src,map_sum,map_smul,slot_ket,pack_turn] at h
  exact h

theorem element (a : Word n d → ℂ) (μ : Sorted n d) (g : Perm n) :
    ∑ i, a i * Coset.fullJ (delta i) μ g = Coset.fullJ a μ g := by
  rw [Finset.sum_eq_single (Coset.recover μ g).val]
  · simp [Coset.fullJ,Coset.J,delta,mul_comm]
  · intro i _ hi
    simp [Coset.fullJ,Coset.J,delta,Ne.symm hi]
  · simp

theorem expand (a : Word n d → ℂ) :
    ∑ i, a i • images (delta i) = images a := by
  simp only [images,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_smul,element]

end FourierSchur.RecursiveCompiler.Alternating

end
end

-- Recursive Compiler Hodge Word
section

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
    Printed (fun i => raw (f i) (g i) (u i)) :=
  ⟨cosetFrontWidth_fast hf hg hu,cosetFront_print hf hg hu hn hd,
    cosetFront_reverse_print hf hg hu hn hd⟩

theorem raw_action (hn : 2≤n) (hd : 2≤d) (hq : 0<q) :
    PortAction (raw n d q).2 (entry (n:=n) (d:=d)) (fun x => images (delta x)) (1/(q:ℝ)) := by
  apply normalized (c:=raw n d q) entry_norm
  · intro a
    rw [expand,images_norm]
  refine ⟨cosetFrontIn _ _ _,cosetFrontOut _ _ _,?_⟩
  intro a
  have t : ‖load (SchurCode.code n d).input a.val‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [SchurCode.load_norm_sq,a.property,one_pow]
  dsimp only
  rw [expand]
  unfold entry
  rw [← SchurFront.input_expansion]
  exact cosetFront_run hn hd hq ⟨a.val,t⟩

def packet (n : ℕ) (p : Perm n) := (FourierCode.code n).input ⟨Fin.last n,p⟩
def unsigned (m : Word n d) :=
  ∑ p : Stab m, Coset.amp (Stab m) • ket (join (code (Packed.mk m)) (packet n p.val))

theorem unsigned_eq (m : Word n d) (hm : Monotone m) :
    images (delta m) = unsigned m :=
  HodgePrepare.block m hm (fun μ g => ket (join (key μ) (packet n g)))

theorem sorted_run (hn : 2≤n) (hd : 2≤d) (hq : 0<q) :
    PortAction (raw n d q).2 (fun m : Sorted n d => entry m.val)
      (fun m => unsigned m.val) (1/(q:ℝ)) := by
  have a := (raw_action hn hd hq).reindex (fun m : Sorted n d => m.val)
  have h : (fun m : Sorted n d => images (delta m.val)) = fun m => unsigned m.val :=
    funext fun m => unsigned_eq m.val m.property
  simp only [Function.comp_def,h] at a
  exact a

end FourierSchur.RecursiveCompiler.Alternating

end
end

-- Recursive Compiler Hodge Sign
section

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
theorem phase_print (hf : Fast f) : Printed (fun i => phase (f i)) := by
  have p := MainShort.uniform_sign hf none
  exact ⟨kickRoom_fast (MainShort.d_fast hf) (MainShort.phase_print hf none),
    p,TMAdjoint.uniform_dagger p⟩

theorem phase_run (n : ℕ) :
    PortAction (phase n).2 (fun g : Perm n => ket (packet n g))
      (fun g => RectSpec.sign g • ket (packet n g)) 0 := by
  refine PortAction.of_exact (pulse_fit n none) (pulse_fit n none) ?_
  intro g
  rw [map_smul]
  have a := image_pulse (n:=n) ⟨Fin.last n,g⟩
  have e : (Transpose.sign g:ℂ) = RectSpec.sign g := by
    simp only [Transpose.sign,RectSpec.sign,Complex.ofReal_intCast]
  rw [← e]
  exact a

def signed (m : Word n d) :=
  ∑ p : Stab m, Coset.amp (Stab m) • RectSpec.sign p.val •
    ket (join (code (Packed.mk m)) (packet n p.val))

def phasePart (n d : ℕ) := leave (digitLength n d) (phase n)

theorem apply_sign (n d : ℕ) :
    PortAction (phasePart n d).2 (fun m : Sorted n d => unsigned m.val)
      (fun m => signed m.val) 0 := by
  let J := fun m : Sorted n d => Stab m.val
  let g := fun x : Σ m, J m => x.2.val
  let b := fun x : Σ m, J m => key x.1
  have a := ((phase_run n).reindex g).carry le_rfl b
  have t := a.superpose (Y:=Sorted n d) (J:=J) (fun m p => ⟨m,p⟩)
    (fun m _ => Coset.amp (J m))
  simp only [Function.comp_apply,g,b,RectMiddle.front_smul,front_ket] at t
  exact t

end FourierSchur.RecursiveCompiler.Alternating

end
end

-- Recursive Compiler Hodge Program
section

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
    Printed (fun i => program (f i) (g i) (u i)) :=
  chain_printed (raw_print hf hg hu hn hd)
    (leave_printed (nprod hf (RowRecursionPrint.digit_fast hg)) (phase_print hf))

theorem program_run (hn : 2≤n) (hd : 2≤d) (hq : 0<q) :
    PortAction (program n d q).2 (fun m : Sorted n d => entry m.val)
      (fun m => signed m.val) (1/(q:ℝ)) := by
  have t := chain_action (c:=raw n d q) (c':=phasePart n d)
    (sorted_run hn hd hq) (apply_sign n d)
  rw [add_zero] at t
  exact t

end FourierSchur.RecursiveCompiler.Alternating

end
end

-- Recursive Compiler Hodge Cost
section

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
    (program n d q).1 ≤ price n d q := by
  obtain ⟨hl,hw⟩ := cosetFront_bound hn hd q
  unfold program phasePart price
  rw [chain_length,chain_width,leave_length]
  refine ⟨Nat.add_le_add hl (MainShort.pulse_size hn none),
    max_le (hw.trans (Nat.le_add_right _ _)) ?_⟩
  have h := MainShort.phase_size hn none
  have hp : digitLength n d + MainShort.D n ≤ 163000000*cosetFrontScale n d q :=
    (cosetFrontOut n d q).trans hw
  change digitLength n d + (MainShort.D n + (2 + (MainShort.size n none + 3))) ≤ _
  have ht := Nat.mul_le_mul hn
    (show 1 ≤ (B n+1)^3 by exact Nat.succ_le_of_lt (by positivity))
  rw [Nat.mul_assoc] at h ⊢
  omega

end FourierSchur.RecursiveCompiler.Alternating

end
end

-- Recursive Compiler Hodge Phase
section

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
    CosetPad.input hk (delta m) = delta (pad hk m) := by
  funext x
  by_cases h : x ∈ Set.range (pad (d:=v) hk)
  · obtain ⟨z,rfl⟩ := h
    rw [CosetPad.input_pad]
    simp only [delta,(CosetPad.pad_injective hk).eq_iff]
  · have e : x ≠ pad hk m := fun e => h ⟨m,e.symm⟩
    simp only [CosetPad.input,dif_neg h,delta,if_neg e]

def alternant (hk : k≤n) (m : Word k v) :=
  ∑ p : Stab m, Coset.amp (Stab m) • RectSpec.sign p.val •
    ket (join (code (Packed.mk (pad hk m))) (packet n (perm hk p.val)))

theorem signed_pad (hk : k≤n) (m : Word k v) (hm : Monotone m) :
    signed (pad hk m) = alternant hk m := by
  let f := fun (μ : Sorted n (v+n)) (g : Perm n) =>
    RectSpec.sign g • ket (join (key μ) (packet n g))
  have t := CosetPad.sum_output hk (delta m) f
  rw [extend_delta,HodgePrepare.block (pad hk m) (sorted hk ⟨m,hm⟩).property f,
    HodgePrepare.block m hm (fun μ g => f (sorted hk μ) (perm hk g))] at t
  simp only [f,HodgeRoute.sign_perm] at t
  exact t

end FourierSchur.RecursiveCompiler.Alternating

end
end
