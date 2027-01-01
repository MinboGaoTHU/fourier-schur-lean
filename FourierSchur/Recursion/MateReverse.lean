import FourierSchur.Recursion.MateParts
import FourierSchur.Uniformity.GridOffset

-- Recursive Compiler Mate Reverse
section

/-! Apply a clean sign kick to a permutation computed on demand.
The data register remains unchanged and the computed packet is uncomputed. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}
open OriginalAlphabet
open Alternating (cellKey span post label row col)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability SmallEraseTM
variable {f g u : ℕ → ℕ}
open RectSpec (sign)
variable {w : ℕ} {l : ℕ → ℕ} {F : ∀ j, BinaryMap (l j) (W (f j))}

def parity (P : BinaryMap w (W n)) := (MainShort.phaseMap n none).comp P
def phase (P : BinaryMap w (W n)) : Box := ⟨kickRoom (parity P),kick (parity P)⟩
theorem phase_fits (P : BinaryMap w (W n)) : w≤(phase P).1 := Nat.le_add_right ..

theorem phase_print (hf : Fast f) (hl : Fast l) (hp : BinaryPrinted F) :
    Printed (fun j => phase (F j)) := by
  have a : BinaryPrinted (fun j => parity (F j)) :=
    (MainShort.phase_print hf none).comp hp hl (recordSize_fast.comp hf)
  have p := kick_print hl a
  exact ⟨kickRoom_fast hl a,p,TMAdjoint.uniform_dagger p⟩

theorem phase_run {P : BinaryMap w (W n)} {x : Bits w} {σ : Perm n}
    (hp : ComputesBits P x (Alternating.packet n σ)) :
    run (phase P).2 (ReachPad (phase_fits P) (ket x)) =
      ReachPad (phase_fits P) (sign σ • ket x) := by
  let a : GateBounds.Images n := ⟨Fin.last n,σ⟩
  have h : StrictMono (fun i => (SignSort.slot a ((SignSort.padded a).symm i)).toNat) := by
    intro i j hij
    simp only [SignSort.slot_val,Equiv.apply_symm_apply]
    exact hij
  have t := MainShort.calculates (x:=(FourierCode.code n).input a)
    (fun _ hx => MainShort.input_keys a hx) (SignSort.padded a).symm h
  have u : ComputesBits (parity P) x (fun _ => SignSort.parity (SignSort.slot a)) := t.comp hp
  have he : (boolPhase (SignSort.parity (SignSort.slot a)):ℂ) = sign σ := by
    have e : (Transpose.sign a.2:ℂ) = sign σ := by
      simp only [a,Transpose.sign,RectSpec.sign,Complex.ofReal_intCast]
    rw [← e,← SignSort.phase_value]
    cases SignSort.parity (SignSort.slot a) <;> simp [boolPhase]
  rw [map_smul]
  change run (kick (parity P))
    (ReachPad (Nat.le_add_right w (2+((parity P).count+3))) (ket x)) =
    _ • ReachPad (Nat.le_add_right w (2+((parity P).count+3))) (ket x)
  rw [ReachPad_add,clean_ket,kick_run u,he]
  rfl

theorem phase_price (hn : 2≤n) (P : BinaryMap w (W n)) :
    (phase P).1+(phase P).2.length ≤ w+25*P.count+25005*Grid.scale n := by
  have h := MainShort.phase_size hn none
  rw [Nat.mul_assoc] at h
  change _ ≤ 1000*Grid.scale n at h
  have z := (Grid.basics n).1
  have t : (phase P).2.length ≤ 24*(P.count+MainShort.size n none)+5 := kick_cost (parity P)
  change w+(2+(P.count+MainShort.size n none+3))+(phase P).2.length ≤ _
  omega

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Kick
section

/-! The reference phase is applied to the preserved Q label and the
remaining phase to the packed filling. The latter is immediately
followed by the reversible switch. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}
open OriginalAlphabet
open Alternating (cellKey span post label row col)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability SmallEraseTM
variable {f g u : ℕ → ℕ}
open RectRegisters (Item)
open RectMiddle (cfg)
open HodgeData (Config Ordered)
open InteractionLayerNext (chain_length chain_width)

def suffix (hn : 2≤n) (d v : ℕ) := chain (phase (permutation hn d v)) (switch hn d v)
def onQ (hn : 2≤n) (d b : ℕ) :=
  (canonical hn d).comp (BinaryMap.fst (packet_pos hn) b)
def reference (hn : 2≤n) (d b : ℕ) := phase (onQ hn d b)

theorem reference_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ i, 2≤f i) :
    Printed (fun i => reference (hn i) (g i) (u i)) := by
  have a := recordSize_fast.comp hf
  exact phase_print hf (nplus a hu)
    ((canonical_print hf hg hn).comp (BinaryPrinted.fst (fun j => packet_pos (hn j)) u)
      (nplus a hu) a)

theorem suffix_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ i, 2≤f i) :
    Printed (fun i => suffix (hn i) (g i) (u i)) :=
  chain_printed (phase_print hf (size_fast hf hg hu) (permutation_print hf hg hu hn))
    (switch_print hf hg hu hn)

theorem reference_run (hn : 2≤n) (h : n=v*d) (hd : d≤n) (hv : v≤n)
    (i : Item n d v) (x : Bits b) :
    run (reference hn d b).2 (ReachPad (phase_fits (onQ hn d b)) (ket (join i.copyQ x))) =
      ReachPad (phase_fits (onQ hn d b)) (RectSpec.sign (order h (standard (cfg i))) •
        ket (join i.copyQ x)) :=
  phase_run ((canonical_run hn h hd hv i).comp (ComputesBits.fst (packet_pos hn) i.copyQ x))

theorem suffix_run (hn : 2≤n) (h : n=v*d) :
    PortAction (suffix hn d v).2
      (fun j : HodgeData.Index n d v => ket (input (back j.1 j.2)))
      (fun j => RectSpec.sign (order h (chosen j.1 j.2)) •
        ket (input (front j.1 (j.1.mate j.2)))) 0 := by
  have a : PortAction (phase (permutation hn d v)).2
      (fun j : HodgeData.Index n d v => ket (input (back j.1 j.2)))
      (fun j => RectSpec.sign (order h (chosen j.1 j.2)) • ket (input (back j.1 j.2))) 0 :=
    PortAction.of_exact (phase_fits _) (phase_fits _) (fun j =>
      phase_run (permutation_run hn h (chosen j.1 j.2)))
  have g : PortAction (switch hn d v).2
      (fun j : HodgeData.Index n d v =>
        RectSpec.sign (order h (chosen j.1 j.2)) • ket (input (back j.1 j.2)))
      (fun j => RectSpec.sign (order h (chosen j.1 j.2)) •
        ket (input (front j.1 (j.1.mate j.2)))) 0 := by
    refine PortAction.of_exact (fits hn d v) (fits hn d v) ?_
    intro j
    rw [map_smul,map_smul,map_smul,switch_run hn h (chosen j.1 j.2)]
  have u := chain_action (c:=phase (permutation hn d v)) (c':=switch hn d v) a g
  rw [add_zero] at u
  exact u

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Charge
section

/-! Ordinary gates and peak width of the two phase computations,
including the generated permutation and its uncomputation. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}
open OriginalAlphabet
open Alternating (cellKey span post label row col)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability SmallEraseTM
variable {f g u : ℕ → ℕ}
open Grid (scale)
open InteractionLayerNext (chain_width chain_length)

theorem reference_cost (hn : 2≤n) (d b : ℕ) :
    (reference hn d b).1+(reference hn d b).2.length ≤ W n+b+54100*scale n := by
  have w := phase_price hn (onQ hn d b)
  have a := Grid.cost hn
  have z := (Grid.basics n).1
  change (reference hn d b).1+(reference hn d b).2.length ≤
    W n+b+25*(0+(Grid.gateCost n+2))+25005*scale n at w
  omega

theorem suffix_cost (hn : 2≤n) (hd : d≤n) (hv : v≤n) :
    (suffix hn d v).1+(suffix hn d v).2.length ≤ 82000*scale n := by
  have w := phase_price hn (permutation hn d v)
  have z := (Grid.basics n).1
  have a := work_bound hn hd hv
  have b := size_bound hd hv
  have c := switch_cost hn hd hv
  change _ ≤ inputSize n d v+25*(work n d v+2)+25005*scale n at w
  unfold suffix
  rw [chain_length,chain_width]
  omega

theorem weighted {I : Type} {m l N : ℕ} {c : Circuit N} {x : I → Space m} {z : I → Space l}
    {δ : ℝ} (h : PortAction c x z δ) (f : I → ℂ) :
    PortAction c (fun j => f j • x j) (fun j => f j • z j) δ := by
  have a := h.superpose (Y:=I) (J:=fun _ => Unit) (fun j _ => j) (fun j _ => f j)
  simpa using a

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Control
section

/-! The redundant zero suffix of a Schur word is precisely the clean
extension of the packed integer word. No gates are needed to add it. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}
open OriginalAlphabet
open Alternating (cellKey span post label row col)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability SmallEraseTM
variable {f g u : ℕ → ℕ}
open Alternating (device rawKet spread entry)
open RectShift (front_ket)
open HodgeData (Config Ordered)

theorem extension (n d v : ℕ) :
    PortAction ([] : Circuit (digitLength n (d+n)+SchurCode.wires n (v+n)))
      (fun s : Filling n d v => ket (input s)) rawKet 0 := by
  refine PortAction.of_exact (Nat.add_le_add_left (SchurCode.word_fits n (v+n)) _)
    le_rfl ?_
  intro s
  have u := Reach.pad_front (SchurCode.word_fits n (v+n)) (data (values s))
    (ket (data (Alternating.column s)))
  have a := congrArg (RectShift.front (data (values s))) (digitPad (Alternating.column s))
  have b := congrArg (ReachPad (Nat.add_le_add_left (SchurCode.word_fits n (v+n))
    (digitLength n (d+n)))) (front_ket (data (values s)) (data (Alternating.column s)))
  exact (b.symm.trans (u.trans a)).trans (ReachPad_self _).symm

theorem unpack (hn : 2≤n) (d v : ℕ) (hq : 0<q) :
    PortAction (Alternating.device hn d v q).2 (fun s : Filling n d v => ket (input s))
      spread (1/(q:ℝ)) := by
  have g := Alternating.action hn d v hq
  have a : PortAction ([] : Circuit (Alternating.device hn d v q).1)
      (fun s : Filling n d v => ket (input s)) rawKet 0 :=
    (extension n d v).pad g.choose
  have u := a.seq g
  rw [zero_add] at u
  exact u

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Phase
section

/-! On every ordered input, compress the alternating state,
compute its sign and complement, and expand on the other side.
The canonical sign is supplied by a phase on the preserved label. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}
open OriginalAlphabet
open Alternating (cellKey span post label row col)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability SmallEraseTM
variable {f g u : ℕ → ℕ}
open HodgeData (Index Config Ordered)
open Alternating (spread)
open InteractionLayerNext.Rows (directed)

def incoming (i : Index n d v) := spread (back i.1 i.2)
def outgoing (i : Index n d v) := spread (front i.1 (i.1.mate i.2))
def block (hn : 2≤n) (d v q : ℕ) :=
  chain (directed (Alternating.device hn d v q) true)
    (chain (suffix hn d v) (Alternating.device hn d v q))

def referenceSign (h : n=v*d) (c : Config n d v) := RectSpec.sign (order h (standard c))
def variableSign (h : n=v*d) (i : Index n d v) := RectSpec.sign (order h (chosen i.1 i.2))
def error (q : ℕ) : ℝ := 1/(q:ℝ)+1/(q:ℝ)

theorem block_run (hn : 2≤n) (h : n=v*d) (hq : 0<q) :
    PortAction (block hn d v q).2
      (fun i : Index n d v => referenceSign h i.1 • incoming i)
      (fun i => HodgeData.phase i • outgoing i) (error q) := by
  have a := unpack hn d v hq
  have u := a.symm.reindex (fun i : Index n d v => back i.1 i.2)
  have w := weighted (a.reindex (fun i : Index n d v => front i.1 (i.1.mate i.2)))
    (variableSign h)
  have t := chain_action (c:=suffix hn d v) (c':=Alternating.device hn d v q)
    (suffix_run hn h) w
  rw [zero_add] at t
  have g : PortAction (block hn d v q).2 (incoming (n:=n) (d:=d) (v:=v))
      (fun i => variableSign h i • outgoing i) (error q) :=
    chain_action (c:=directed (Alternating.device hn d v q) true)
      (c':=chain (suffix hn d v) (Alternating.device hn d v q)) u t
  have b := weighted g (fun i => referenceSign h i.1)
  have e (i : Index n d v) : referenceSign h i.1 * variableSign h i = HodgeData.phase i :=
    relative h i.1 i.2
  simp only [smul_smul,e] at b
  exact b

variable {l : ℕ → ℕ}
theorem block_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hl : Fast l)
    (hn : ∀ i, 2≤f i) :
    Printed (fun i => block (hn i) (g i) (u i) (l i)) := by
  have a := Alternating.printed hf hg hu hl hn
  have b : Printed (fun i => directed (Alternating.device (hn i) (g i) (u i) (l i)) true) :=
    ⟨a.1,a.2.2,TMAdjoint.uniform_dagger a.2.2⟩
  exact chain_printed b (chain_printed (suffix_print hf hg hu hn) a)

theorem block_cost (hn : 2≤n) (hd : d≤n) (hv : v≤n) (q : ℕ) :
    (block hn d v q).2.length ≤
      4*Alternating.price n (v+n) q + 93000*Grid.scale n := by
  have a := Alternating.cost hn hd hv q
  have b := suffix_cost hn hd hv
  simp only [block,InteractionLayerNext.chain_length,directed,if_true,
    Model.dagger,List.length_map,List.length_reverse]
  omega

end FourierSchur.RecursiveCompiler.Complement

end
end
