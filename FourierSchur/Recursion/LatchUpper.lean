import FourierSchur.Recursion.LatchRest

-- Recursive Compiler Latch Upper
section

/-! The middle transform, including the reversible parsers, has linear width up to logarithms. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open Grid (scale)
open InteractionLayerNext (chain_width)
open Direct.Explicit (Box)
open SchurSlice (W)
open MainShort (B)
open InteractionLayerNext.Order (wordSize)
variable {q : ℕ}

theorem held_width (p : ℕ) (c : Box) : (leave p c).1 = p+c.1 := rfl
theorem reverse_width (c : Box) : (InteractionLayerNext.Rows.directed c true).1 = c.1 := rfl

theorem middle_width (hn : 2≤n) (hd : d≤n) (hv : v≤n) (q : ℕ) :
    (CutWords.middle hn d v q).1 ≤ 2*Alternating.price n (v+n) q + 88000*scale n := by
  obtain ⟨a,b,c,e⟩ := CutWords.widths hn hd hv
  have j := (Grid.basics n).1
  have f := CutWords.count_cost hn hd hv
  have g : (CutWords.unpack hn d v).1 ≤ 2600*scale n := by
    change CutWords.short n d + CutWords.wide n d v + (0+CutWords.count n d v) +
      (0+CutWords.count n d v)+3 ≤ _
    omega
  have i : (CutWords.repack hn d v).1 ≤ 2600*scale n := by
    change CutWords.wide n d v + CutWords.two n d + (0+CutWords.count n d v) +
      (0+CutWords.count n d v)+3 ≤ _
    omega
  have h := Alternating.cost hn hd hv q
  have t := Complement.suffix_cost hn hd hv
  have u := Complement.reference_cost hn d (digitLength n d+Complement.inputSize n d v)
  unfold CutWords.middle
  rw [chain_width,chain_width,Complement.transform,Complement.circuit,chain_width,
    Complement.applyQ,Complement.followed,held_width,held_width,Complement.block,chain_width,
    reverse_width,chain_width]
  unfold CutWords.wide at b
  omega

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Prefix
section

/-! Width of the three Fourier calls on the same register bank. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open Grid (scale)
open InteractionLayerNext (chain_width)
open Direct.Explicit (Box)
open SchurSlice (W)
open MainShort (B)
open InteractionLayerNext.Order (wordSize)
variable {q : ℕ}
open Direct.Explicit
variable {N : ℕ}

theorem first_width (hn : 2≤n) (hd : 2≤d) (hs : d≤n) (N : ℕ) :
    (Lane.ready hn hd N).1 ≤ 163000000*cosetFrontScale n (d+n) (Lane.denominator N)
      + 3*scale n + (Binary.callAt N n).1 := by
  have a := RecursiveTransform.Front.ordinary_fee hn hd (Lane.denominator N)
  have b : Lane.keySize n d ≤ scale n :=
    Alternating.payload_limit (n:=n) (d:=d+n) (by omega)
  have c : n*B n ≤ scale n := Nat.mul_le_mul_left _
    ((Nat.le_succ _).trans (Nat.le_self_pow (by decide) _))
  have j : SchurVariable.u n ≤ scale n :=
    (Nat.le_mul_of_pos_left (B n) (by omega : 0<n)).trans c
  rw [Lane.ready,Lane.applyFourier,chain_width,Lane.useKey,held_width,held_width]
  omega

theorem bundle_width (n d : ℕ) (p : Lane.Pieces) (S : Box) :
    (Lane.bundle n d p S).1 ≤
      p.init.1 + p.middle.1 + p.swap.1 + W n + wordSize n d + S.1 := by
  have e : W n = RectRegisters.W n := rfl
  simp only [Lane.bundle,Lane.finish,Lane.unpack,chain_width,reverse_width,held_width,Lane.withWord]
  omega

theorem raw_width (hn : 2≤n) (hd : 2≤d) (hs : d≤n) (hv : v≤n) (N : ℕ) :
    (Lane.rectangle hn hd v N).1 ≤ 2*Alternating.price n (v+n) (Lane.denominator (N+1)) +
      135000*scale n + 163000000*cosetFrontScale n (d+n) (Lane.denominator N) +
      (Binary.callAt N n).1 := by
  have a := Top.create_cost
    (s:=(⟨∅,rfl,fun _ _ _ hc => (Finset.notMem_empty _ hc).elim⟩ : Tableaux.Shape 0)) hn hs v
  have b := Exchange.cost hn hs
  have c := middle_width hn hs hv (Lane.denominator (N+1))
  have t := (CutWords.widths hn hs hv).2.2.1
  unfold CutWords.short at t
  have e := first_width hn hd hs N
  apply (bundle_width n d (Lane.pieces hn d v N) (Lane.ready hn hd N)).trans
  dsimp only [Lane.pieces,Lane.fill] at *
  omega

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch First
section

/-! Polynomial workspace and the actual Fourier charge at the packed address. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open Grid (scale)
open InteractionLayerNext (chain_width)
open Direct.Explicit (Box)
open SchurSlice (W)
open MainShort (B)
open InteractionLayerNext.Order (wordSize)
variable {q : ℕ}
open Direct.Explicit
variable {N : ℕ}

theorem rectangle_width (hn : 2≤n) (hd : 2≤d) (hs : d≤n) (hv : v≤n)
    (h : (n:ℝ) ≤ Real.exp N) :
    (Lane.rectangle hn hd v N).1 ≤ Lane.coefficient*n*(N+2)^5 + (Binary.callAt N n).1 := by
  have h' : (n:ℝ) ≤ Real.exp (N+1:ℕ) :=
    h.trans (Real.exp_le_exp.mpr (by exact_mod_cast Nat.le_succ N))
  have a := Lane.scale h' hv
  have b := Lane.scale_bounded h'
  have c : cosetFrontScale n (d+n) (Lane.denominator N) ≤ 4*6^4*n*(N+1+1)^5 :=
    (Lane.scale h hs).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _))
  have p : Alternating.price n (v+n) (Lane.denominator (N+1)) =
      163000000*cosetFrontScale n (v+n) (Lane.denominator (N+1)) + 25000*scale n := by
    change _ + 25000*n*(B n+1)^3 = _ + 25000*(n*(B n+1)^3)
    rw [Nat.mul_assoc]
  apply (raw_width hn hd hs hv N).trans
  rw [p]
  change _ ≤ Lane.coefficient*n*(N+1+1)^5+_
  rw [Nat.mul_assoc] at a b c ⊢
  unfold Lane.coefficient
  omega

theorem rectangle_amount (hn : 2≤n) (hd : 2≤d) (hs : d≤n) (hv : v≤n)
    (h : (n:ℝ) ≤ Real.exp N) :
    amount (Lane.rectangle hn hd v N) ≤
      7*(Lane.coefficient*n*(N+2)^5) + 3*amount (Binary.callAt N n) := by
  have a := Lane.rectangle_bill hn hd h hs hv
  have b := rectangle_width hn hd hs hv h
  unfold amount
  omega

open InteractionLayerNext.Rows (pack)
open RowRecursionPrice (Input width delta)
variable {L s : ℕ}

theorem packed_amount (x : Input L M r s w) (h : (M:ℝ) ≤ Real.exp N) :
    let z := pack N L M r s w
    amount (Lane.dispatch z) ≤
      7*(Lane.coefficient*M*(N+2)^5) + 3*amount (Binary.actual z) := by
  have hd : 2≤2*delta L r := by have := (RowRecursionPrice.cut_ok x).2.1; omega
  have hv := (RowRecursionPrice.width_ok x).1
  have a := Nat.le_mul_of_pos_right (2*delta L r) hv
  have b := Nat.le_mul_of_pos_left (width M r w) (by omega : 0<2*delta L r)
  have u : 2*delta L r * width M r w ≤ M := (RowRecursionPrice.boundary_ok x).2.2
  dsimp only
  rw [Lane.on_pack hd hv,Binary.decode]
  exact (rectangle_amount (hd.trans a) hd a b ((Nat.cast_le.mpr u).trans h)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ u))) _)

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Column
section

/-! Billed decomposition of the very same three Fourier lists, including the adjoint occurrences. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open QueryPhysical
open RowExtension (Paid)
open Ledger (serial spectator line four)
open InteractionLayerNext.Rows (directed pack execute)
open RowRecursionPrice (Input delta width retained tolerance)
open Direct.Explicit
open PulseSlot.Variable.Physical.Digit.Unified
variable {lib : Library} {H : ℝ} {J j k b s L N : ℕ} {T E : ℕ → Cell}

theorem inverse {a : Cell} (p : Paid lib a.2 J K H) :
    Paid lib (directed a true).2 J K H := p.dagger

theorem bundle_paid (n d : ℕ) (p : Lane.Pieces) (S : Box)
    (u : Paid lib S.2 J K H) :
    Paid lib (Lane.bundle n d p S).2 (Lane.fixed p + 3*J) (3*K) H := by
  have a := spectator (x:=directed S true) (inverse (a:=S) u) (RectRegisters.W n)
  have b := spectator (x:=S) u (InteractionLayerNext.Order.wordSize n d)
  have c := spectator (x:=Lane.withWord n d S) b (RectRegisters.W n)
  have d' := inverse (a:=Lane.withWord n d S) b
  have l := serial (x:=p.init) (y:=Lane.unpack n S) (Paid.gates lib _ H) a
  have t := serial (x:=chain p.init (Lane.unpack n S)) (y:=p.middle) l (Paid.gates lib _ H)
  have h := serial (x:=leave (RectRegisters.W n) (Lane.withWord n d S)) (y:=p.swap)
    c (Paid.gates lib _ H)
  have r := serial (x:=chain (leave (RectRegisters.W n) (Lane.withWord n d S)) p.swap)
    (y:=directed (Lane.withWord n d S) true) h d'
  have y := serial (x:=chain (chain p.init (Lane.unpack n S)) p.middle)
    (y:=Lane.finish n d S p.swap) t r
  rw [show 0+K+0+(K+0+K)=3*K by omega] at y
  exact y.relax (by unfold Lane.fixed;omega)

theorem ready_paid (hn : 2≤n) (hd : 2≤d) (h : (n:ℝ) ≤ Real.exp N) (hs : d≤n)
    (u : Paid lib (Binary.callAt N n).2 J K H) :
    Paid lib (Lane.ready hn hd N).2 (163000000*(4*6^4*n*(N+1)^5)+J) K H := by
  let a := RecursiveTransform.Front.ordinary hn hd (Lane.denominator N)
  let F := Binary.callAt N n
  have b := spectator (x:=F) u (Lane.keySize n d)
  have t := spectator (x:=leave (Lane.keySize n d) F) b (SchurVariable.u n)
  have s := serial (x:=a) (y:=Lane.useKey n d F) (Paid.gates lib _ H) t
  rw [Nat.zero_add] at s
  have e := (RecursiveTransform.Front.ordinary_fee hn hd (Lane.denominator N)).trans
    (Nat.mul_le_mul_left _ (Lane.scale h hs))
  exact s.relax (Nat.add_le_add_right ((Nat.le_add_left _ _).trans e) _)

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Vector
section

/-! Substitution at the exact width and precision of the row request. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open QueryPhysical
open RowExtension (Paid)
open Ledger (serial spectator line four)
open InteractionLayerNext.Rows (directed pack execute)
open RowRecursionPrice (Input delta width retained tolerance)
open Direct.Explicit
open PulseSlot.Variable.Physical.Digit.Unified
variable {lib : Library} {H : ℝ} {J j k b s L N : ℕ} {T E : ℕ → Cell}

theorem rectangle_paid (hn : 2≤n) (hd : 2≤d) (hs : d≤n) (hv : v≤n)
    (h : (n:ℝ)≤Real.exp N) (u : Paid lib (Binary.callAt N n).2 J K H) :
    Paid lib (Lane.rectangle hn hd v N).2 (Lane.coefficient*n*(N+2)^5+3*J) (3*K) H := by
  apply (bundle_paid n d (Lane.pieces hn d v N) (Lane.ready hn hd N)
    (ready_paid hn hd h hs u)).relax
  have a := Lane.part_cost hn h hs hv
  have e : 4*6^4*n*(N+1)^5 ≤ 4*6^4*n*(N+1+1)^5 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
  unfold Lane.coefficient
  rw [Nat.add_mul,Nat.add_mul]
  have t : 3*163000000*(4*6^4)*n*(N+2)^5 = 3*163000000*(4*6^4*n*(N+1+1)^5) := by ring
  rw [t]
  omega

theorem at_address (x : Input L M r s w) (h : (M:ℝ)≤Real.exp N)
    (u : Paid lib (Binary.actual (pack N L M r s w)).2 J K H) :
    Paid lib (Lane.dispatch (pack N L M r s w)).2
      (Lane.coefficient*M*(N+2)^5+3*J) (3*K) H := by
  have hd : 2≤2*delta L r := by have := (RowRecursionPrice.cut_ok x).2.1; omega
  have hv := (RowRecursionPrice.width_ok x).1
  have a := Nat.le_mul_of_pos_right (2*delta L r) hv
  have b := Nat.le_mul_of_pos_left (width M r w) (by omega : 0<2*delta L r)
  have t : 2*delta L r * width M r w ≤ M := (RowRecursionPrice.boundary_ok x).2.2
  rw [Lane.on_pack hd hv]
  rw [Binary.decode] at u
  exact (rectangle_paid (hd.trans a) hd a b ((Nat.cast_le.mpr t).trans h) u).relax
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ t)) _)

theorem work_paid (x : Input L M r s w) (h : (M:ℝ)≤Real.exp N)
    (e : Paid lib (E (pack N L M r s w)).2 J K H)
    (u : Paid lib (Binary.actual (pack N L M r s w)).2 j k H) :
    Paid lib (Insertion.work E Lane.dispatch (pack N L M r s w)).2
      (AppendRoute.fee M+J+(Lane.coefficient*M*(N+2)^5+3*j)) (3*k+K) H := by
  rw [Insertion.work_eq x]
  have hs := (RowRecursionPrice.dimensions x).2.2.1.trans_le
    (x.upper.trans (Nat.mul_le_mul_left 2 x.site))
  exact Ledger.insertion _ (by omega) _ _ (RowRecursionPrice.boundary_ok x).2.2 _
    e (at_address x h u)

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end
