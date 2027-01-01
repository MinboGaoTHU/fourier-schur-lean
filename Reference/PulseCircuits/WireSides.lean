import Reference.PulseCircuits.WireRows
import Reference.AlphabetCircuits.Port

-- Pulse Slot Wire Sides
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two polarities have independent literal gate lists, physical devices, control depths, call counts and ordinary gate allowances. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

variable {o dep calls cost cols : Bool → ℕ} {device : ∀ i, Circuit (o i)}
variable {U : Bool → ℕ}

def sides {o : Bool → ℕ} (device : ∀ i, Circuit (o i)) (dep calls cost : Bool → ℕ)
    (F : Circuit N) : Prop :=
  ∃ parts : Bool → Circuit N, F = parts true ++ parts false ∧
    ∀ i, Visit.budget (device i) (dep i) (parts i) (calls i) (cost i)

def sideCalls (b : ℕ) (calls : Bool → ℕ) (i : Bool) := (b+3)*calls i
def sideFee (b n : ℕ) (cost : Bool → ℕ) (i : Bool) :=
  14*live b n+(b+3)*(14*n+cost i)+1

theorem sides_route {F : Circuit N} (h : sides device dep calls cost F)
    (e : Fin N ≃ Fin m) : sides device dep calls cost (relabel e F) := by sorry

theorem split_duplex (hn : 0 < n) {V : ∀ i, Circuit (U i)}
    (hv : ∀ i, Visit.budget (device i) (dep i) (V i) (calls i) (cost i)) :
    sides device dep calls (fun i => 14*n+cost i+1) (duplex hn U V) := by sorry

theorem split_combine (hb : b ≤ m) (hn : 0 < n)
    {V : ∀ i, Fin (m+2) → Circuit (n+U i)}
    (hv : ∀ i j, Visit.budget (device i) (dep i) (V i j) (calls i) (cost i)) :
    sides device dep (sideCalls b calls) (sideFee b n cost) (Query.combine hb hn U V) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Receipt
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The transcript follows the actual order of the two signs, including reversal under dagger and separate squared tensor widths. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

variable {o dep calls cost cols : Bool → ℕ} {device : ∀ i, Circuit (o i)}
variable {U : Bool → ℕ}

def installedParts {o : Bool → ℕ} (device : ∀ i, Circuit (o i)) (dep cols : Bool → ℕ) :
    Library := fun n b c => ∃ i, Visit.parts (device i) (cols i) (dep i) n b c

def transcript (calls cols : Bool → ℕ) :=
  List.replicate (calls true) (cols true) ++ List.replicate (calls false) (cols false)

theorem transcript_weight (calls cols : Bool → ℕ) :
    squares (transcript calls cols) =
      calls true*(cols true)^2+calls false*(cols false)^2 := by sorry

theorem installedParts_priced
    (hp : ∀ i, 22^(dep i)*(device i).length ≤ (cols i)^2*R) :
    Priced (installedParts device dep cols) R := by sorry

theorem side_paid (i : Bool) {F : Circuit N} (cols : Bool → ℕ)
    (hp : Visit.Tiles (device i) (dep i) F m g) :
    Billed (installedParts device dep cols) F g (List.replicate m (cols i)) ∧
    Billed (installedParts device dep cols) (dagger F) g (List.replicate m (cols i)) := by sorry

theorem sides_bill {F : Circuit N} (h : sides device dep calls cost F) (cols : Bool → ℕ) :
    ∃ g ≤ cost true+cost false,
      Billed (installedParts device dep cols) F g (transcript calls cols) ∧
      Billed (installedParts device dep cols) (dagger F) g (transcript calls cols).reverse := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Duplex
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Error and transcript on exactly the same relabelled gate list, with independent physical supply for each sign. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

variable {o dep calls cost cols : Bool → ℕ} {device : ∀ i, Circuit (o i)}
variable {U : Bool → ℕ}

def arrived (F : Circuit N) (b K D j : ℕ) (ε : ℝ) : Prop :=
  ∃ h : size b K (Nat.clog 2 j) ≤ N,
    ∀ v : Sections b K j, Supported D v →
      let x := initial v
      let y := initial (pulse D digital v)
      ‖defect F h x y‖ ≤ ‖x‖*ε ∧
      ‖defect (dagger F) h y x‖ ≤ ‖x‖*ε

theorem split_error {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Restrict.Fits p w K j D}
    (hb : b ≤ m) (hk : 0 < K)
    {V : ∀ i, Fin (m+2) → Circuit (dataWidth K p w+U i)}
    (hδ : 0 ≤ δ)
    (hu : ∀ i, valid (u:=U i) (b:=m) (device i) (dep i) (calls i) (cost i) h hw hc i δ (V i))
    {v : Sections b K j} (hv : Supported D v)
    {x y : Space (1+live b (dataWidth K p w))} (hx : Manifest h v x)
    (hy : Manifest h (pulse D digital v) y) :
    let n := dataWidth K p w
    let e := Nat.add_le_add_left (Nat.le_add_right (live b n) (extra b n U)) 1
    ‖defect (Query.combine hb (positive hk p w) U V) e x y‖ ≤ ‖x‖*tol b δ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Terminal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The external payload has the canonical contiguous ordering. Both orientations are charged on that same ordered list. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

variable {o dep calls cost cols : Bool → ℕ} {device : ∀ i, Circuit (o i)}
variable {U : Bool → ℕ}

theorem route_arrived (h : j ≤ 2^p*2^w) (ht : digits p w = Nat.clog 2 j+t)
    (e : 1+live b (dataWidth K p w) ≤ N) (F : Circuit N) {ε : ℝ}
    (hh : ∀ v : Sections b K j, Supported D v →
      ‖defect F e (encoded h v) (encoded h (pulse D digital v))‖ ≤ ‖encoded h v‖ * ε) :
    arrived (relabel (route ht e) F) b K D j ε := by sorry

attribute [local irreducible] dataWidth spanSize live Query.combine encoded
theorem split_routed {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Restrict.Fits p w K j D}
    (hb : b ≤ m) (hk : 0 < K)
    {V : ∀ i, Fin (m+2) → Circuit (dataWidth K p w+U i)}
    (hδ : 0 ≤ δ) {ε : ℝ} (hε : tol b δ ≤ ε)
    (hu : ∀ i, valid (u:=U i) (b:=m) (device i) (dep i) (calls i) (cost i) h hw hc i δ (V i)) :
    let e := fits_size b (dataWidth K p w) U
    let F := relabel (route (Nat.add_sub_of_le (bits_fit h)).symm e)
      (Query.combine hb (positive hk p w) U V)
    sides device dep (sideCalls b calls) (sideFee b (dataWidth K p w) cost) F ∧
    arrived F b K D j ε := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived Labels
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact map from the physical, little-endian contiguous rows to BitCircuit's logical array positions. Only this label map reads BitCircuit.loc. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

variable {lib : Library} {l : List ℕ} {ε H₀ : ℝ}
open OriginalAlphabet.Empty (Same)

def wordLabels (K j : ℕ) : Fin ((K+K)*Nat.clog 2 j) ≃ Fin (width (Word (K+K) j)) :=
  finProdFinEquiv.symm.trans (BitCircuit.loc (Fin (K+K)) (width (Fin j)))

theorem wordLabels_apply (v : Word (K+K) j) :
    code v ∘ wordLabels K j = fields (K:=K) v := by sorry

def maskLabels (K : ℕ) : Fin ((K+K)*1) ≃ Fin (width (Bits K × Bits K)) :=
  finProdFinEquiv.symm.trans
   ((Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl (Fin 1))).trans
    ((Equiv.sumProdDistrib _ _ _).trans
     ((Equiv.sumCongr (BitCircuit.loc (Fin K) 1) (BitCircuit.loc (Fin K) 1)).trans
       finSumFinEquiv)))

theorem maskLabels_apply (c : Controls b K) :
    code c.2.2 ∘ maskLabels K = masksAt c := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Resolve polarity, signed time and both mask arrays without touching any inactive letter. The permutation is fixed solely by the public dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

variable {lib : Library} {l : List ℕ} {ε H₀ : ℝ}
open OriginalAlphabet.Empty (Same)

theorem same_read {x : Bits n} {y : Bits m} (e : n = m) (h : Same x y) :
    y ∘ finCongr e = x := by sorry

def clockSwap (n m a : ℕ) : Fin (1+(n+(m+a))) ≃ Fin ((n+(1+m))+a) :=
  (finCongr (show 1+(n+(m+a)) = ((1+n)+m)+a by omega)).trans
    (RowMove.combine ((RowMove.combine (exchange 1 n) (Equiv.refl (Fin m))).trans
      (finCongr (Nat.add_assoc n 1 m))) (Equiv.refl (Fin a)))

theorem clockSwap_read (t : Bits n) (d : Bits 1) (masks : Bits m) (w : Bits a) :
    join (join t (join d masks)) w ∘ clockSwap n m a =
      join d (join t (join masks w)) := by sorry

def labels (b K j : ℕ) : Fin (size b K (Nat.clog 2 j)) ≃ Fin (wiresCount b K j) :=
  (RowMove.combine (Equiv.refl (Fin 1)) (RowMove.combine (Equiv.refl (Fin (2*b+4)))
    (RowMove.combine (maskLabels K) (wordLabels K j)))).trans
     (clockSwap (2*b+4) (width (Bits K × Bits K)) (width (Word (K+K) j)))

theorem code_join {α β : Type} [Encoding α] [Encoding β] (x : α) (y : β) :
    code (x,y) = join (code x) (code y) := by sorry

theorem labels_read (c : Controls b K) (w : Word (K+K) j) :
    code (c,w) ∘ labels b K j = compact c w := by sorry

theorem labels_size (b K j : ℕ) : size b K (Nat.clog 2 j) = wiresCount b K j := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived State
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The contiguous address convention and the logical convention are isometric on the entire register, including inactive payloads and a common auxiliary suffix. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

variable {lib : Library} {l : List ℕ} {ε H₀ : ℝ}
open OriginalAlphabet.Empty (Same)

open PulseRoutePlace (padWires defect_norm)

theorem labels_state (v : Sections b K j) :
    transport (labels b K j) (initial v) = QueryPhysical.state v := by sorry

theorem label_norm (v : Sections b K j) : ‖initial v‖ = ‖QueryPhysical.state v‖ := by sorry

theorem logical_room (h : size b K (Nat.clog 2 j) ≤ N) : wiresCount b K j ≤ N := by sorry

def labelWires (h : size b K (Nat.clog 2 j) ≤ N) : Equiv.Perm (Fin N) :=
  padWires (labels b K j) (N-size b K (Nat.clog 2 j)) (Nat.add_sub_of_le h)
    ((congrArg (· + (N-size b K (Nat.clog 2 j))) (labels_size b K j).symm).trans
      (Nat.add_sub_of_le h))

def logical (h : size b K (Nat.clog 2 j) ≤ N) (F : Circuit N) :=
  relabel (labelWires (j:=j) h) F

theorem logical_length (h : size b K (Nat.clog 2 j) ≤ N) (F : Circuit N) :
    (logical (j:=j) h F).length = F.length := by sorry

theorem logical_inverse (h : size b K (Nat.clog 2 j) ≤ N) (F : Circuit N) :
    dagger (logical (j:=j) h F) = logical (j:=j) h (dagger F) := by sorry

theorem logical_defect (h : size b K (Nat.clog 2 j) ≤ N) (F : Circuit N) (x y : Sections b K j) :
    ‖defect (logical (j:=j) h F) (logical_room h) (QueryPhysical.state x) (QueryPhysical.state y)‖ =
      ‖defect F h (initial x) (initial y)‖ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Implementation of the exact digital relation by a supplied gate list. The two orientations share the same clean width, transcript and cost. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

variable {lib : Library} {l : List ℕ} {ε H₀ : ℝ}
open OriginalAlphabet.Empty (Same)

def implements (F : Circuit N) (b K j D : ℕ) (δ : ℝ) : Prop :=
  ∃ h : wiresCount b K j ≤ N,
    ∀ x y, digitalStep b K j D x y →
      ‖defect F h x y‖ ≤ δ*‖x‖ ∧ ‖defect (dagger F) h y x‖ ≤ δ*‖y‖

theorem arrived.pad {F : Circuit N} (ha : arrived F b K D j ε) :
    size b K (Nat.clog 2 j) ≤ N := by sorry

theorem arrived.logical_step {F : Circuit N} (ha : arrived F b K D j ε) :
    implements (logical (j:=j) ha.pad F) b K j D ε := by sorry

theorem implements.weaken {F : Circuit N}
    (h : implements F b K j D ε) (he : ε ≤ δ) : implements F b K j D δ := by sorry

theorem implements.compiles {F : Circuit N} (h : implements F b K j D δ)
    (hf : Billed lib F g l) (hw : N-wiresCount b K j ≤ B)
    (hg : g ≤ B) (hq : squares l ≤ B) (hl : ∀ a ∈ l, (a:ℝ) ≤ H₀) :
    Compiles lib (digitalStep b K j D) B H₀ δ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived Parts
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A stable library permits zero additional gates. The physical compiler's list is relabelled once, on its original number of wires. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

variable {lib : Library} {l : List ℕ} {ε H₀ : ℝ}
open OriginalAlphabet.Empty (Same)

def closesUnderWires (lib : Library) : Prop :=
  ∀ {m a} {V : Circuit m}, lib m a V → ∀ e : Equiv.Perm (Fin m), lib m a (relabel e V)

theorem relabel_trace (hc : closesUnderWires lib) {F : Circuit N}
    (hf : Billed lib F g l) (e : Equiv.Perm (Fin N)) : Billed lib (relabel e F) g l := by sorry

theorem parts_close (Z : Circuit s) (a d : ℕ) : closesUnderWires (Visit.parts Z a d) := by sorry

theorem arrived.labeled {F : Circuit N} (h : arrived F b K D j ε)
    (hf : Billed lib F g l) (hr : Billed lib (dagger F) g l) (hc : closesUnderWires lib) :
    let G := logical (j:=j) h.pad F
    G.length = F.length ∧ Billed lib G g l ∧ Billed lib (dagger G) g l ∧
      implements G b K j D ε := by sorry

theorem arrived.compile_stable {F : Circuit N} (h : arrived F b K D j ε)
    (hf : Billed lib F g l) (hr : Billed lib (dagger F) g l) (hc : closesUnderWires lib)
    (hw : N-wiresCount b K j ≤ B) (hg : g ≤ B)
    (hq : squares l ≤ B) (hl : ∀ a ∈ l, (a:ℝ) ≤ H₀) (he : ε ≤ δ) :
    Compiles lib (digitalStep b K j D) B H₀ δ := by sorry

theorem arrived.compile_parts {F : Circuit N} (h : arrived F b K D j ε)
    (hf : Billed (Visit.parts Z a d) F g l) (hr : Billed (Visit.parts Z a d) (dagger F) g l)
    (hw : N-wiresCount b K j ≤ B) (hg : g ≤ B)
    (hq : squares l ≤ B) (hl : ∀ t ∈ l, (t:ℝ) ≤ H₀) (he : ε ≤ δ) :
    Compiles (Visit.parts Z a d) (digitalStep b K j D) B H₀ δ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived Swaps
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An explicit SWAP list for an arbitrary supplied wire permutation. The recursion visits each input address once and never consults the core circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

variable {lib : Library} {l : List ℕ} {ε H₀ : ℝ}
open OriginalAlphabet.Empty (Same)

def transposition (i j : Fin n) : Circuit n :=
  if h : i = j then [] else
    [BinaryQFT.localGate (BinaryQFT.pair i j h) (.inr rfl) (Toffoli.perm Reach.flipTwo)]

theorem transposition_cost (i j : Fin n) : (transposition i j).length ≤ 1 := by sorry

theorem transposition_run (i j : Fin n) (x : Bits n) :
    run (transposition i j) (ket x) = ket (x ∘ Equiv.swap i j) := by sorry

noncomputable def swapList : List (Fin n) → Equiv.Perm (Fin n) → Circuit n
  | [],_ => []
  | i::is,e => transposition (e i) i ++ swapList is (e.trans (Equiv.swap (e i) i))

theorem swapList_cost (is : List (Fin n)) (e : Equiv.Perm (Fin n)) :
    (swapList is e).length ≤ is.length := by sorry

theorem swapList_run (is : List (Fin n)) (e : Equiv.Perm (Fin n))
    (he : ∀ i, i ∉ is → e i = i) (x : Bits n) : run (swapList is e) (ket x) = ket (x ∘ e) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived Adapter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The fixed logical-to-physical adapter acts only on the live prefix. It is independent of F, the device library, the cutoff budget and the workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

variable {lib : Library} {l : List ℕ} {ε H₀ : ℝ}
open OriginalAlphabet.Empty (Same)

open PulseGrid (extendCircuit extend_length extend_action)

def labelPermutation (b K j : ℕ) : Equiv.Perm (Fin (wiresCount b K j)) :=
  (finCongr (labels_size b K j).symm).trans (labels b K j)

def adapter (h : size b K (Nat.clog 2 j) ≤ N) : Circuit N :=
  extendCircuit (logical_room (j:=j) h)
    (swapList (List.finRange (wiresCount b K j)) (labelPermutation b K j))

theorem adapter_length (h : size b K (Nat.clog 2 j) ≤ N) :
    (adapter (j:=j) h).length ≤ size b K (Nat.clog 2 j) := by sorry

theorem padded_read (e : n = m) (hn : n ≤ N) (hm : m ≤ N) (x : Bits m) :
    ReachPad hn (ket (x ∘ finCongr e)) = ReachPad hm (ket x) := by sorry

theorem adapter_basis (h : size b K (Nat.clog 2 j) ≤ N) (c : Controls b K) (w : Word (K+K) j) :
    run (adapter (j:=j) h) (ReachPad (logical_room h) (ket (code (c,w)))) =
      ReachPad h (ket (compact c w)) := by sorry

theorem adapter_run (h : size b K (Nat.clog 2 j) ≤ N) (v : Sections b K j) :
    run (adapter (j:=j) h) (ReachPad (logical_room h) (QueryPhysical.state v)) =
      ReachPad h (initial v) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived Compile
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Arbitrary gate libraries need no closure assumption. Keep the core gate list unchanged between explicit SWAP prefixes and their adjoints. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

variable {lib : Library} {l : List ℕ} {ε H₀ : ℝ}
open OriginalAlphabet.Empty (Same)

theorem arrived.adapted {F : Circuit N} (h : arrived F b K D j ε)
    (hf : Billed lib F g l) (hr : Billed lib (dagger F) g l) :
    let W := adapter (j:=j) h.pad
    let G := wrap W F
    let k := W.length+g+W.length
    W.length ≤ size b K (Nat.clog 2 j) ∧
      G.length = W.length + F.length + W.length ∧
      Billed lib G k l ∧ Billed lib (dagger G) k l ∧ implements G b K j D ε := by sorry

theorem arrived.compiles {F : Circuit N} (h : arrived F b K D j ε)
    (hf : Billed lib F g l) (hr : Billed lib (dagger F) g l)
    (hw : N-wiresCount b K j ≤ B) (hg : g+2*size b K (Nat.clog 2 j) ≤ B)
    (hq : squares l ≤ B) (hl : ∀ t ∈ l, (t:ℝ) ≤ H₀) (he : ε ≤ δ) :
    Compiles lib (digitalStep b K j D) B H₀ δ := by sorry

theorem arrived.compile_budget {F : Circuit N} (h : arrived F b K D j ε)
    (hf : Billed lib F g l) (hr : Billed lib (dagger F) g l)
    (hw : N ≤ B) (hg : g+2*N ≤ B)
    (hq : squares l ≤ B) (hl : ∀ t ∈ l, (t:ℝ) ≤ H₀) (he : ε ≤ δ) :
    Compiles lib (digitalStep b K j D) B H₀ δ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived Native
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical order places time first, then polarity and the two masks, then the contiguous little-endian letters. The dictionary only interprets labels in the abstract state model. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

variable {lib : Library} {l : List ℕ} {ε H₀ : ℝ}
open OriginalAlphabet.Empty (Same)

open PulseRoutePlace (padWires defect_norm)

def nativeWidth (b K j : ℕ) := (2*b+4+(1+(K+K)*1))+(K+K)*Nat.clog 2 j

def dictionary (b K j : ℕ) : Fin (nativeWidth b K j) ≃ Fin (wiresCount b K j) :=
  RowMove.combine (RowMove.combine (Equiv.refl (Fin (2*b+4)))
    (RowMove.combine (Equiv.refl (Fin 1)) (maskLabels K))) (wordLabels K j)

def nativeCode (c : Controls b K) (v : Word (K+K) j) : Bits (nativeWidth b K j) :=
  join (join (code c.1) (join (code c.2.1) (masksAt c))) (fields (K:=K) v)

theorem dictionary_read (c : Controls b K) (v : Word (K+K) j) :
    code (c,v) ∘ dictionary b K j = nativeCode c v := by sorry

def header (b K j : ℕ) : Fin (size b K (Nat.clog 2 j)) ≃ Fin (nativeWidth b K j) :=
  clockSwap (2*b+4) ((K+K)*1) ((K+K)*Nat.clog 2 j)

theorem header_read (c : Controls b K) (v : Word (K+K) j) :
    nativeCode c v ∘ header b K j = compact c v := by sorry

def nativeState (v : Sections b K j) : Space (nativeWidth b K j) :=
  ∑ z : Controls b K × Word (K+K) j, v z.1 z.2 • ket (nativeCode z.1 z.2)

theorem dictionary_state (v : Sections b K j) :
    transport (dictionary b K j) (nativeState v) = QueryPhysical.state v := by sorry

theorem header_state (v : Sections b K j) :
    transport (header b K j) (initial v) = nativeState v := by sorry

def nativeStep (b K j D : ℕ) (x y : Space (nativeWidth b K j)) :=
  digitalStep b K j D (transport (dictionary b K j) x) (transport (dictionary b K j) y)

theorem nativeStep_iff {x y : Space (nativeWidth b K j)} :
    nativeStep b K j D x y ↔
      ∃ v : Sections b K j, Supported D v ∧ x = nativeState v ∧ y = nativeState (pulse D digital v) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived Binary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A polynomial-time binary address machine for all physical register moves, independent of the logical labeling convention. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

variable {lib : Library} {l : List ℕ} {ε H₀ : ℝ}
open OriginalAlphabet.Empty (Same)

open PulseRoutePlace (padWires)

theorem header_size (b K j : ℕ) : size b K (Nat.clog 2 j) = nativeWidth b K j := by sorry

def headerWires (h : size b K (Nat.clog 2 j) ≤ N) : Equiv.Perm (Fin N) :=
  padWires (header b K j) (N-size b K (Nat.clog 2 j)) (Nat.add_sub_of_le h)
    ((congrArg (· + (N-size b K (Nat.clog 2 j))) (header_size b K j).symm).trans
      (Nat.add_sub_of_le h))

def nativeOrder (h : size b K (Nat.clog 2 j) ≤ N) (F : Circuit N) :=
  relabel (headerWires (j:=j) h) F

def headerAddr (b : ℕ) := suffix (1+(2*b+4)) (flip 1 (2*b+4))

theorem header_addr (b K j : ℕ) : exactAddr (headerAddr b) (header b K j) := by sorry

theorem headerWires_addr (h : size b K (Nat.clog 2 j) ≤ N) :
    exactAddr (headerAddr b) (headerWires (j:=j) h) := by sorry

theorem headerAddr_fast (hi : Fast I) : computes (fun z => headerAddr (I z)) := by sorry

theorem generated_order {F : ∀ z, Circuit (S z)}
    (hi : Fast I) (hs : Fast S) (hw : ∀ z, size (I z) (J z) (Nat.clog 2 (T z)) ≤ S z)
    (hf : Generation.Uniform parameters S F) :
    let G := fun z => nativeOrder (j:=T z) (hw z) (F z)
    Generation.Uniform parameters S G ∧
    Generation.Uniform parameters S (fun z => dagger (G z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The generated time-first circuit has exactly the same digital action, gate count and paid transcript, using the stated interpretation of physical rows. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

variable {lib : Library} {l : List ℕ} {ε H₀ : ℝ}
open OriginalAlphabet.Empty (Same)

def nativeWorks (F : Circuit N) (b K j D : ℕ) (ε : ℝ) :=
  ∃ h : nativeWidth b K j ≤ N, ∀ x y, nativeStep b K j D x y →
    ‖defect F h x y‖ ≤ ε*‖x‖ ∧ ‖defect (dagger F) h y x‖ ≤ ε*‖y‖

theorem canonical_room (h : size b K (Nat.clog 2 j) ≤ N) : nativeWidth b K j ≤ N := by sorry

theorem native_defect (h : size b K (Nat.clog 2 j) ≤ N) (F : Circuit N) (x y : Sections b K j) :
    ‖defect (nativeOrder (j:=j) h F) (canonical_room h) (nativeState x) (nativeState y)‖ =
      ‖defect F h (initial x) (initial y)‖ := by sorry

theorem native_norm (v : Sections b K j) : ‖nativeState v‖ = ‖QueryPhysical.state v‖ := by sorry

theorem arrived.native_works {F : Circuit N} (ha : arrived F b K D j ε) :
    nativeWorks (nativeOrder (j:=j) ha.pad F) b K j D ε := by sorry

theorem arrived.native_paid {F : Circuit N} (h : arrived F b K D j ε)
    (hf : Billed lib F g l) (hr : Billed lib (dagger F) g l) (hc : closesUnderWires lib) :
    let G := nativeOrder (j:=j) h.pad F
    G.length = F.length ∧ Billed lib G g l ∧ Billed lib (dagger G) g l ∧
      nativeWorks G b K j D ε := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Vacua Print Clock Spectator
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The memory prefix remains clean when the external clock is prepared.
Both the memory and the source gate list can depend on the generating input. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open Model Model.Generation Control
open NandCompiler (join ket zeros)
open GridFlagAux (pack_turn place_ket turn)
open SmallEraseTM (parameters uniform_flat)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet OriginalAlphabet.Retained
open OriginalAlphabet.GridPrinter.Request (Input)
open OriginalAlphabet.Fan.Request (input input_fast)
open OriginalAlphabet.ActiveKeys (clockReady spectator)
open PulseCompact (beside)
variable {A C : ℝ} {n : ℕ}
attribute [local irreducible] Nat.unpair

def clockSpectator (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ)
    (V : Circuit (Timed.clock A C (input z))) : Circuit (ActiveKeys.spectator A C a dual M z) :=
  beside (M z) (clockTape A C a dual (input z) V)

theorem clockSpectator_length (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ)
    (V : Circuit (Timed.clock A C (input z))) :
    (clockSpectator A C a dual M z V).length = V.length := by sorry

theorem clockSpectator_action (a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ)
    {V : Circuit (Timed.clock A C (input z))} {t : Bits (Timed.clock A C (input z))}
    (hv : run V (ket (zeros _)) = ket t) :
    run (clockSpectator A C a dual M z V) (ket (zeros _)) =
      ket (join (zeros (M z)) (clockReady A C a dual (input z) t)) := by sorry

theorem clockSpectator_uniform (a : ℝ) (dual : Bool) (M : ℕ → ℕ)
    {Z : ℕ → ℕ} (hZ : Fast Z) (hM : Fast (fun i => M (Z i)))
    {V : ∀ i, Circuit (Timed.clock A C (input (Z i)))} (hv : Uniform parameters _ V) :
    Uniform parameters _ (fun i => clockSpectator A C a dual M (Z i) (V i)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end
