import Reference.Recursion.MateReverse

-- Recursive Compiler Mate Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lift the ordered-basis action to the whole alternating subspace.
The coefficient vector may have any norm, including zero. -/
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
open HodgeData (Index Config Ordered wedge scale expand_wedge scaled_hodge)
open RectSpec (hodge alt)
open RectRegisters (Item)
open RectMiddle (cfg front_sum front_smul)
open RectShift (front_ket)
variable {I : Type} {l : ℕ → ℕ}

def srcBits (c : Config n d v) (z : Word c.n d) : Bits (inputSize n d v) :=
  pair (pad c.hn c.u) (pad c.hn z)
def dstBits (c : Config n d v) (x : Word c.k d) : Bits (inputSize n d v) :=
  pair (pad c.hk c.m) (pad c.hk x)
def src (c : Config n d v) (a : Word c.n d → ℂ) :=
  ∑ z, a z • ket (srcBits c z)
def dst (c : Config n d v) (a : Word c.n d → ℂ) :=
  ∑ x, hodge c.m c.u c.a c.b a x • ket (dstBits c x)
def amplitude (c : Config n d v) (a : Word c.n d → ℂ) (z : Ordered c.u d) :=
  scale c.u * a z.val

theorem source_eq (h : n=v*d) (c : Config n d v) (a : Word c.n d → ℂ) (ha : alt c.u a) :
    referenceSign h c • src c a =
    ∑ z : Ordered c.u d, amplitude c a z • referenceSign h c • incoming ⟨c,z⟩ := by sorry

theorem target_eq (c : Config n d v) (a : Word c.n d → ℂ) (ha : alt c.u a) :
    dst c a = ∑ z : Ordered c.u d, amplitude c a z • HodgeData.phase ⟨c,z⟩ • outgoing ⟨c,z⟩ := by sorry

theorem arbitrary (hn : 2≤n) (h : n=v*d) (hq : 0<q)
    (c : I → Config n d v) (a : ∀ i, Word (c i).n d → ℂ) (ha : ∀ i, alt (c i).u (a i)) :
    PortAction (block hn d v q).2
      (fun i => referenceSign h (c i) • src (c i) (a i))
      (fun i => dst (c i) (a i)) (error q) := by sorry

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The canonical sign is generated inside the program from the
original tableau. A spectator of any fixed width can hold the first word. -/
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
open HodgeData (Index Config Ordered wedge scale expand_wedge scaled_hodge)
open RectSpec (hodge alt)
open RectRegisters (Item)
open RectMiddle (cfg front_sum front_smul)
open RectShift (front_ket)
variable {I : Type} {l : ℕ → ℕ}
variable (i : I → Item n d v) (x : I → Bits b)
  (a : ∀ j, Word (cfg (i j)).n d → ℂ)
def embed (i : Item n d v) (x : Bits b) (u : Space (inputSize n d v)) :=
  RectShift.front i.copyQ (RectShift.front x u)

def applyQ (hn : 2≤n) (d v b : ℕ) := reference hn d (b+inputSize n d v)
def followed (hn : 2≤n) (d v b q : ℕ) := leave (W n) (leave b (block hn d v q))
def circuit (hn : 2≤n) (d v b q : ℕ) := chain (applyQ hn d v b) (followed hn d v b q)

theorem applyQ_run (hn : 2≤n) (h : n=v*d) (hd : d≤n) (hv : v≤n) :
    PortAction (applyQ hn d v b).2
      (fun j => embed (i j) (x j) (src (cfg (i j)) (a j)))
      (fun j => embed (i j) (x j) (referenceSign h (cfg (i j)) • src (cfg (i j)) (a j))) 0 := by sorry

theorem circuit_run (hn : 2≤n) (h : n=v*d) (hd : d≤n) (hv : v≤n) (hq : 0<q)
    (ha : ∀ j, alt (cfg (i j)).u (a j)) :
    PortAction (circuit hn d v b q).2
      (fun j => embed (i j) (x j) (src (cfg (i j)) (a j)))
      (fun j => embed (i j) (x j) (dst (cfg (i j)) (a j))) (error q) := by sorry

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Specialize to rectangular Schur slices and sum over the untouched
first word. The result uses the paper's positive phase. -/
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
open HodgeData (Index Config Ordered wedge scale expand_wedge scaled_hodge)
open RectSpec (hodge alt)
open RectRegisters (Item)
open RectMiddle (cfg front_sum front_smul)
open RectShift (front_ket)
variable {I : Type} {l : ℕ → ℕ}
open RectMiddle (slice)
open SchurFront (zeroWord)
open InteractionLayerNext (chain_length)

def held (hd : 2≤d) (i : Item n d v) (x : Word i.l.val d) : Bits (digitLength n d) :=
  data (zeroWord hd i.l x)
def before (hd : 2≤d) (i : Item n d v) (x : Word i.l.val d) (z : Word i.n d) :=
  join i.copyQ (join (held hd i x) (srcBits (cfg i) z))
def after (hd : 2≤d) (i : Item n d v) (x y : Word i.l.val d) :=
  join i.copyQ (join (held hd i x) (dstBits (cfg i) y))
def left (hd : 2≤d) (i : Item n d v) :=
  ∑ x, ∑ z, slice i x z • ket (before hd i x z)
def right (hd : 2≤d) (i : Item n d v) :=
  ∑ x, ∑ y, RectTrace.W1 i.P i.L.C i.hd x y • ket (after hd i x y)

def transform (hn : 2≤n) (d v q : ℕ) := circuit hn d v (digitLength n d) q

theorem transform_run (hn : 2≤n) (h : n=v*d) (hd : 2≤d) (hd' : d≤n) (hv : v≤n) (hq : 0<q) :
    PortAction (transform hn d v q).2 (left (n:=n) (v:=v) hd) (right hd) (error q) := by sorry

theorem transform_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hl : Fast l)
    (hn : ∀ i, 2≤f i) :
    Printed (fun j => transform (hn j) (g j) (u j) (l j)) := by sorry

theorem transform_cost (hn : 2≤n) (hd : d≤n) (hv : v≤n) (q : ℕ) :
    (transform hn d v q).2.length ≤
      4*Alternating.price n (v+n) q + 148000*Grid.scale n := by sorry

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Compact
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Identify the boundary registers in the same address order used by
the three Fourier calls. No Fourier register is permuted for free. -/
set_option autoImplicit false
set_option maxHeartbeats 320000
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
open HodgeData (Index Config Ordered wedge scale expand_wedge scaled_hodge)
open RectSpec (hodge alt)
open RectRegisters (Item)
open RectMiddle (cfg front_sum front_smul)
open RectShift (front_ket)
variable {I : Type} {l : ℕ → ℕ}
open InteractionLayerNext.Order (wordSize pairSize wordOrder)
open Direct.Explicit.Lane (upper lower basis pairVector)
open SchurFront (zeroWord variableWord)
open PulseRoutePlace (transport_ket)
open RecursiveTransform.Front (stack_join)
open RectMiddle (slice)

def tagged (hd : 2≤d) (k : Fin (n+1)) (x : Word k.val d) : Bits (wordSize n d) :=
  join (code k) (data (zeroWord hd k x))

def whole (hd : 2≤d) (i : Item n d v) (x : Word i.l.val d) (z : Word i.n d) :=
  join i.copyQ (tagged hd i.last (Fin.append x z))

def double (hd : 2≤d) (i : Item n d v) (x y : Word i.l.val d) :=
  join i.copyQ (join (tagged hd i.l x) (tagged hd i.l y))

theorem at_upper (hd : 2≤d) (i : Item n d v) :
    upper hd i = ∑ x, ∑ z, slice i x z • ket (whole hd i x z) := by sorry

theorem packed_pair (hd : 2≤d) (k : Fin (n+1)) (x y : Word k.val d) :
    join (variableWord hd k x) (variableWord hd k y) ∘ InteractionLayerNext.Order.order n d =
      join (tagged hd k x) (tagged hd k y) := by sorry

theorem at_lower (hd : 2≤d) (i : Item n d v) :
    lower hd i = ∑ x, ∑ y, RectTrace.W1 i.P i.L.C i.hd x y • ket (double hd i x y) := by sorry

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Packet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Extend the exact reversible word conversions to the coherent
rectangle state before and after the middle transformation. -/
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
open HodgeData (Index Config Ordered wedge scale expand_wedge scaled_hodge)
open RectSpec (hodge alt)
open RectRegisters (Item)
open RectMiddle (cfg front_sum front_smul)
open RectShift (front_ket)
variable {I : Type} {l : ℕ → ℕ}
open InteractionLayerNext.Order (wordSize pairSize wordOrder)
open Direct.Explicit.Lane (upper lower basis pairVector)
open SchurFront (zeroWord variableWord)
open PulseRoutePlace (transport_ket)
open RecursiveTransform.Front (stack_join)
open RectMiddle (slice)

abbrev Words (n d v : ℕ) := Σ i : Item n d v, Word i.l.val d × Word i.n d
abbrev Pairs (n d v : ℕ) := Σ i : Item n d v, Word i.l.val d × Word i.l.val d
variable {P : Box}
theorem open_action (hd : 2≤d)
    (u : PortAction P.2 (fun j : Words n d v => ket (whole hd j.1 j.2.1 j.2.2))
      (fun j => ket (before hd j.1 j.2.1 j.2.2)) 0) :
    PortAction P.2 (upper (n:=n) (v:=v) hd) (left hd) 0 := by sorry

theorem close_action (hd : 2≤d)
    (u : PortAction P.2 (fun j : Pairs n d v => ket (after hd j.1 j.2.1 j.2.2))
      (fun j => ket (double hd j.1 j.2.1 j.2.2)) 0) :
    PortAction P.2 (right (n:=n) (v:=v) hd) (lower hd) 0 := by sorry

end FourierSchur.RecursiveCompiler.Complement

end
end
