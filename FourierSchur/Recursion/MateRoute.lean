import FourierSchur.Recursion.MateReverse

-- Recursive Compiler Mate Route
section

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
    ∑ z : Ordered c.u d, amplitude c a z • referenceSign h c • incoming ⟨c,z⟩ := by
  rw [src,expand_wedge c.hu ha,Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [smul_comm]
  rfl

theorem target_eq (c : Config n d v) (a : Word c.n d → ℂ) (ha : alt c.u a) :
    dst c a = ∑ z : Ordered c.u d, amplitude c a z • HodgeData.phase ⟨c,z⟩ • outgoing ⟨c,z⟩ := by
  rw [dst,expand_wedge c.hm (RectHodge.alternating c.hf ha),← Equiv.sum_comp c.mate]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [scaled_hodge c.hf ha (c.mate_full z),smul_smul]
  rfl

theorem arbitrary (hn : 2≤n) (h : n=v*d) (hq : 0<q)
    (c : I → Config n d v) (a : ∀ i, Word (c i).n d → ℂ) (ha : ∀ i, alt (c i).u (a i)) :
    PortAction (block hn d v q).2
      (fun i => referenceSign h (c i) • src (c i) (a i))
      (fun i => dst (c i) (a i)) (error q) := by
  have b := (block_run hn h hq).superpose (Y:=I) (J:=fun i => Ordered (c i).u d)
    (fun i z => ⟨c i,z⟩) (fun i => amplitude (c i) (a i))
  simp only [source_eq h _ _ (ha _),target_eq _ _ (ha _)]
  exact b

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Run
section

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
      (fun j => embed (i j) (x j) (referenceSign h (cfg (i j)) • src (cfg (i j)) (a j))) 0 := by
  let J := fun j => Word (cfg (i j)).n d
  let bits := fun t : Σ j, J j => join (x t.1) (srcBits (cfg (i t.1)) t.2)
  let init := fun t : Σ j, J j => ket (join (i t.1).copyQ (bits t))
  have g : PortAction (applyQ hn d v b).2 init
      (fun t => referenceSign h (cfg (i t.1)) • init t) 0 :=
    PortAction.of_exact (phase_fits (onQ hn d (b+inputSize n d v)))
      (phase_fits (onQ hn d (b+inputSize n d v)))
      (fun t => reference_run hn h hd hv (i t.1) (bits t))
  have u := g.superpose (J:=J) (fun j y => ⟨j,y⟩) a
  simp only [embed,src,Finset.smul_sum,front_sum,front_smul,front_ket]
  simp only [smul_comm (referenceSign h _) (a _ _)]
  exact u

theorem circuit_run (hn : 2≤n) (h : n=v*d) (hd : d≤n) (hv : v≤n) (hq : 0<q)
    (ha : ∀ j, alt (cfg (i j)).u (a j)) :
    PortAction (circuit hn d v b q).2
      (fun j => embed (i j) (x j) (src (cfg (i j)) (a j)))
      (fun j => embed (i j) (x j) (dst (cfg (i j)) (a j))) (error q) := by
  have he : 0 ≤ error q := by unfold error; positivity
  have u := arbitrary hn h hq (fun j => cfg (i j)) a ha
  have g := chain_action (c:=applyQ hn d v b) (c':=followed hn d v b q)
    (applyQ_run i x a hn h hd hv) ((u.carry he x).carry he (fun j => (i j).copyQ))
  rw [zero_add] at g
  exact g

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Bridge
section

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
    PortAction (transform hn d v q).2 (left (n:=n) (v:=v) hd) (right hd) (error q) := by
  let T := RectMiddle.Row n d v
  have a := circuit_run (fun j : T => j.1) (fun j => held hd j.1 j.2)
    (fun j => slice j.1 j.2) hn h hd' hv hq
    (fun j => RectDet.tail_alt j.1.P j.1.hd j.1.hv j.1.L j.2)
  have t := a.superpose (Y:=Item n d v) (J:=fun i => Word i.l.val d)
    (fun i x => ⟨i,x⟩) (fun _ _ => 1)
  have e : (right (n:=n) (v:=v) hd) = fun i : Item n d v =>
      ∑ x, ∑ y, RectImage.stage i.L x y • ket (after hd i x y) := by
    funext i
    rw [RectImage.stage_eq,right]
  rw [e]
  simp only [embed,src,dst,one_smul,front_sum,front_smul,front_ket] at t
  exact t

theorem transform_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hl : Fast l)
    (hn : ∀ i, 2≤f i) :
    Printed (fun j => transform (hn j) (g j) (u j) (l j)) :=
  chain_printed
    (reference_print hf hg (nplus (digitLength_fast hf hg) (size_fast hf hg hu)) hn)
    (leave_printed (recordSize_fast.comp hf)
      (leave_printed (digitLength_fast hf hg) (block_print hf hg hu hl hn)))

theorem transform_cost (hn : 2≤n) (hd : d≤n) (hv : v≤n) (q : ℕ) :
    (transform hn d v q).2.length ≤
      4*Alternating.price n (v+n) q + 148000*Grid.scale n := by
  have a := reference_cost hn d (digitLength n d+inputSize n d v)
  have c := block_cost hn hd hv q
  have t := Alternating.payload_limit (d:=d) (n:=n) (by omega)
  have u := size_bound hd hv
  have w : W n ≤ 5*Grid.scale n := by
    change (n*4+1)*B n ≤ _
    have hb : n*B n ≤ Grid.scale n := Nat.mul_le_mul_left _
      ((Nat.le_succ _).trans (Nat.le_self_pow (by decide) _))
    calc
      _ ≤ (5*n)*B n := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hb
  unfold transform circuit applyQ followed
  rw [chain_length,leave_length,leave_length]
  omega

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Compact
section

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
    upper hd i = ∑ x, ∑ z, slice i x z • ket (whole hd i x z) := by
  change RectShift.front i.copyQ (PulseRoutePlace.transport (wordOrder n d).symm
    (∑ w : Word (i.l.val+i.n) d, RectSpec.schur i.L.S i.L.hr w •
      ket (variableWord hd i.last w))) = _
  rw [← (RectTrace.asPair i.l.val i.n d).sum_comp,Fintype.sum_prod_type]
  simp only [map_sum,map_smul,front_sum,front_smul,transport_ket,front_ket,
    Equiv.symm_symm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  exact congrArg (fun w => slice i x z • ket (join i.copyQ w))
    (RecursiveTransform.Front.word hd i.last (Fin.append x z))

theorem packed_pair (hd : 2≤d) (k : Fin (n+1)) (x y : Word k.val d) :
    join (variableWord hd k x) (variableWord hd k y) ∘ InteractionLayerNext.Order.order n d =
      join (tagged hd k x) (tagged hd k y) := by
  have e := stack_join (wordOrder n d) (wordOrder n d) (variableWord hd k x) (variableWord hd k y)
  exact e.trans (congrArg₂ join (RecursiveTransform.Front.word hd k x) (RecursiveTransform.Front.word hd k y))

theorem at_lower (hd : 2≤d) (i : Item n d v) :
    lower hd i = ∑ x, ∑ y, RectTrace.W1 i.P i.L.C i.hd x y • ket (double hd i x y) := by
  simp only [lower,pairVector,RectWalk.columns,map_sum,map_smul,front_sum,front_smul,
    transport_ket,front_ket,Equiv.symm_symm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  exact congrArg (fun w => RectTrace.W1 i.P i.L.C i.hd x y • ket (join i.copyQ w))
    (packed_pair hd i.l x y)

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Packet
section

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
    PortAction P.2 (upper (n:=n) (v:=v) hd) (left hd) 0 := by
  have t := u.superpose (Y:=Item n d v) (J:=fun i => Word i.l.val d × Word i.n d)
    (fun i x => ⟨i,x⟩) (fun i x => slice i x.1 x.2)
  have w := funext (at_upper (n:=n) (v:=v) hd)
  rw [w]
  simp only [Fintype.sum_prod_type] at t
  exact t
theorem close_action (hd : 2≤d)
    (u : PortAction P.2 (fun j : Pairs n d v => ket (after hd j.1 j.2.1 j.2.2))
      (fun j => ket (double hd j.1 j.2.1 j.2.2)) 0) :
    PortAction P.2 (right (n:=n) (v:=v) hd) (lower hd) 0 := by
  have t := u.superpose (Y:=Item n d v) (J:=fun i => Word i.l.val d × Word i.l.val d)
    (fun i x => ⟨i,x⟩) (fun i x => RectTrace.W1 i.P i.L.C i.hd x.1 x.2)
  have w := funext (at_lower (n:=n) (v:=v) hd)
  rw [w]
  simp only [Fintype.sum_prod_type] at t
  exact t

end FourierSchur.RecursiveCompiler.Complement

end
end
