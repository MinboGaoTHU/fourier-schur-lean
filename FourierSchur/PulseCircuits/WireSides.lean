import FourierSchur.PulseCircuits.WireRows
import FourierSchur.AlphabetCircuits.Port

-- Pulse Slot Wire Sides
section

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
    (e : Fin N ≃ Fin m) : sides device dep calls cost (relabel e F) := by
  obtain ⟨parts,rfl,hp⟩ := h
  exact ⟨fun i => relabel e (parts i),List.map_append,
    fun i => (hp i).rename e⟩

theorem split_duplex (hn : 0 < n) {V : ∀ i, Circuit (U i)}
    (hv : ∀ i, Visit.budget (device i) (dep i) (V i) (calls i) (cost i)) :
    sides device dep calls (fun i => 14*n+cost i+1) (duplex hn U V) := by
  let a := U true+U false
  let block := fun i => Select.play hn a (0 : Fin 1) (arms n U V i) ++ toggle (n+(n+a))
  refine ⟨block,?_,?_⟩
  · simp only [duplex,fork,block,a,List.append_assoc]
  intro i
  have hu : Visit.budget (device i) (dep i) (arms n U V i) (calls i) (cost i) :=
    Visit.extend (hv i) _
  exact (Select.play_budget hn (0 : Fin 1) hu).join (Visit.ordinary _ _ (toggle (n+(n+a))))

theorem split_combine (hb : b ≤ m) (hn : 0 < n)
    {V : ∀ i, Fin (m+2) → Circuit (n+U i)}
    (hv : ∀ i j, Visit.budget (device i) (dep i) (V i j) (calls i) (cost i)) :
    sides device dep (sideCalls b calls) (sideFee b n cost) (Query.combine hb hn U V) :=
  split_duplex (live_pos b n)
    (U:=fun i => spanSize b n (U i)) (calls:=sideCalls b calls)
    (cost:=fun i => (b+3)*(14*n+cost i)) (V:=fun i => drive hb hn (U i) (V i))
    (fun i => (drive_cost (a:=U i) hb hn (U:=V i) (hv i)).1)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Receipt
section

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
      calls true*(cols true)^2+calls false*(cols false)^2 := by
  rw [transcript,squares_append,Visit.parts_weight,Visit.parts_weight]

theorem installedParts_priced
    (hp : ∀ i, 22^(dep i)*(device i).length ≤ (cols i)^2*R) :
    Priced (installedParts device dep cols) R := by
  rintro n b c ⟨i,h⟩
  exact Visit.parts_priced (hp i) n b c h

theorem side_paid (i : Bool) {F : Circuit N} (cols : Bool → ℕ)
    (hp : Visit.Tiles (device i) (dep i) F m g) :
    Billed (installedParts device dep cols) F g (List.replicate m (cols i)) ∧
    Billed (installedParts device dep cols) (dagger F) g (List.replicate m (cols i)) :=
  ⟨Visit.parts_paid (fun h => ⟨i,rfl,.inl h⟩) hp,
    Visit.parts_paid (fun h => ⟨i,rfl,.inr h⟩) (Visit.tiles_dagger hp)⟩

theorem sides_bill {F : Circuit N} (h : sides device dep calls cost F) (cols : Bool → ℕ) :
    ∃ g ≤ cost true+cost false,
      Billed (installedParts device dep cols) F g (transcript calls cols) ∧
      Billed (installedParts device dep cols) (dagger F) g (transcript calls cols).reverse := by
  obtain ⟨parts,rfl,hp⟩ := h
  obtain ⟨a,ha,ht⟩ := hp true
  obtain ⟨c,hc,hf⟩ := hp false
  have hp' := side_paid (device:=device) (dep:=dep) true cols ht
  have hn' := side_paid (device:=device) (dep:=dep) false cols hf
  refine ⟨a+c,Nat.add_le_add ha hc,.seq hp'.1 hn'.1,?_⟩
  rw [transcript,List.reverse_append,List.reverse_replicate,List.reverse_replicate,
    Nat.add_comm a c,show dagger (parts true ++ parts false) = dagger (parts false) ++ dagger (parts true)
      by rw [dagger,List.reverse_append,List.map_append]; rfl]
  exact .seq hn'.2 hp'.2

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Duplex
section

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
    ‖defect (Query.combine hb (positive hk p w) U V) e x y‖ ≤ ‖x‖*tol b δ := by
  let bound := ∑ i, ∑ j, (V i j).length
  have lengths (i : Bool) (j : Fin (m+2)) : (V i j).length ≤ bound :=
    (Finset.single_le_sum (f:=fun j => (V i j).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f:=fun i => ∑ j, (V i j).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  -- The analytic estimate is independent of the chosen device. Charge the
  -- whole lists as ordinary gates here. The physical bill uses split_combine.
  have hv' (i : Bool) : valid (u:=U i) (b:=m) (device false) (dep false) 0 bound
      h hw hc i δ (V i) :=
    fun j => ⟨(Visit.ordinary _ _ _).mono (lengths i j),(hu i j).2⟩
  exact Query.complete_error (U:=U) (V:=V) (f:=fun _ => 0) (Z:=device false) (d:=dep false)
    (B:=bound) (h:=h) (hw:=hw) (hc:=hc) (v:=v) (x:=x) (y:=y)
    hb hk hδ hv' hv hx hy

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Terminal
section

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
    arrived (relabel (route ht e) F) b K D j ε := by
  refine ⟨route_le ht e,?_⟩
  intro v hv
  dsimp only
  refine Query.inverse _ _ _ _ _ ?_
  rw [route_defect h ht e,norm_initial h ht,← encoded_norm h v]
  exact hh v hv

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
    arrived F b K D j ε := by
  intro e F
  have ht := (Nat.add_sub_of_le (bits_fit h)).symm
  have hs := split_combine (U:=U) (V:=V) (device:=device) (dep:=dep) (calls:=calls)
    (cost:=cost) hb (positive hk p w) (fun i j => (hu i j).1)
  refine ⟨sides_route hs (route ht e),route_arrived h ht e
    (Query.combine hb (positive hk p w) U V) ?_⟩
  intro v hv
  have hh := split_error (device:=device) (dep:=dep) (calls:=calls) (cost:=cost)
    (h:=h) (hw:=hw) (hc:=hc) (U:=U) (v:=v) (V:=V) (x:=encoded h v)
    (y:=encoded h (pulse D digital v)) hb hk hδ hu hv (encoded_manifest h v) (encoded_manifest h _)
  exact hh.trans (mul_le_mul_of_nonneg_left hε (norm_nonneg _))

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived Labels
section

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
    code v ∘ wordLabels K j = fields (K:=K) v := by
  funext i
  obtain ⟨⟨a,t⟩,rfl⟩ :=
    (finProdFinEquiv : Fin (K+K) × Fin (Nat.clog 2 j) ≃ _).surjective i
  rw [Function.comp_apply,wordLabels,Equiv.trans_apply,Equiv.symm_apply_apply,code_loc]
  exact (congrFun (field_read v a) t).symm

def maskLabels (K : ℕ) : Fin ((K+K)*1) ≃ Fin (width (Bits K × Bits K)) :=
  finProdFinEquiv.symm.trans
   ((Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl (Fin 1))).trans
    ((Equiv.sumProdDistrib _ _ _).trans
     ((Equiv.sumCongr (BitCircuit.loc (Fin K) 1) (BitCircuit.loc (Fin K) 1)).trans
       finSumFinEquiv)))

theorem maskLabels_apply (c : Controls b K) :
    code c.2.2 ∘ maskLabels K = masksAt c := by
  funext i
  obtain ⟨⟨a,t⟩,rfl⟩ := (finProdFinEquiv : Fin (K+K) × Fin 1 ≃ _).surjective i
  have he : masksAt c (finProdFinEquiv (a,t)) = code (join c.2.2.1 c.2.2.2 a) t :=
    congrFun (mask_read c a) t
  rw [he]
  obtain ⟨a,rfl⟩ := (finSumFinEquiv : Fin K ⊕ Fin K ≃ _).surjective a
  cases a with
  | inl a =>
    have h : maskLabels K (finProdFinEquiv (left K K a,t)) =
        left _ (width (Bits K)) (BitCircuit.loc (Fin K) 1 (a,t)) := by
      simp only [maskLabels,NandCompiler.left,Equiv.prodCongr_apply,Prod.map,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    rw [show finSumFinEquiv (Sum.inl a : Fin K ⊕ Fin K) = left K K a from rfl,
      Function.comp_apply,h,join_left]
    exact (Fin.append_left (code c.2.2.1) (code c.2.2.2) _).trans (code_loc c.2.2.1 a t)
  | inr a =>
    have h : maskLabels K (finProdFinEquiv (right K K a,t)) =
        right (width (Bits K)) _ (BitCircuit.loc (Fin K) 1 (a,t)) := by
      simp only [maskLabels,NandCompiler.right,Equiv.prodCongr_apply,Prod.map,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    rw [show finSumFinEquiv (Sum.inr a : Fin K ⊕ Fin K) = right K K a from rfl,
      Function.comp_apply,h,join_right]
    exact (Fin.append_right (code c.2.2.1) (code c.2.2.2) _).trans (code_loc c.2.2.2 a t)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived Order
section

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
    y ∘ finCongr e = x := by
  subst m
  rw [eq_of_heq h.bits]
  rfl

def clockSwap (n m a : ℕ) : Fin (1+(n+(m+a))) ≃ Fin ((n+(1+m))+a) :=
  (finCongr (show 1+(n+(m+a)) = ((1+n)+m)+a by omega)).trans
    (RowMove.combine ((RowMove.combine (exchange 1 n) (Equiv.refl (Fin m))).trans
      (finCongr (Nat.add_assoc n 1 m))) (Equiv.refl (Fin a)))

theorem clockSwap_read (t : Bits n) (d : Bits 1) (masks : Bits m) (w : Bits a) :
    join (join t (join d masks)) w ∘ clockSwap n m a =
      join d (join t (join masks w)) := by
  have hh : join t (join d masks) ∘ finCongr (Nat.add_assoc n 1 m) = join (join t d) masks :=
    same_read _ ⟨(Nat.add_assoc _ _ _),(Same.assoc t d masks).bits.symm⟩
  rw [clockSwap,Equiv.coe_trans,← Function.comp_assoc,join_order,Equiv.coe_trans,
    ← Function.comp_assoc,hh,join_order,exchange_bits]
  exact same_read _ ((Same.assoc d t (join masks w)).trans (Same.assoc (join d t) masks w))

def labels (b K j : ℕ) : Fin (size b K (Nat.clog 2 j)) ≃ Fin (wiresCount b K j) :=
  (RowMove.combine (Equiv.refl (Fin 1)) (RowMove.combine (Equiv.refl (Fin (2*b+4)))
    (RowMove.combine (maskLabels K) (wordLabels K j)))).trans
     (clockSwap (2*b+4) (width (Bits K × Bits K)) (width (Word (K+K) j)))

theorem code_join {α β : Type} [Encoding α] [Encoding β] (x : α) (y : β) :
    code (x,y) = join (code x) (code y) := by
  apply bits_ext
  · intro i; rw [join_left]; exact Fin.append_left _ _ _
  intro i; rw [join_right]; exact Fin.append_right _ _ _

theorem labels_read (c : Controls b K) (w : Word (K+K) j) :
    code (c,w) ∘ labels b K j = compact c w := by
  rw [code_join,show code c = join (code c.1) (join (code c.2.1) (code c.2.2)) by
    rw [← code_join,← code_join]]
  erw [labels,Equiv.coe_trans,← Function.comp_assoc,clockSwap_read,join_order,join_order,
    join_order,maskLabels_apply,wordLabels_apply]
  rfl

theorem labels_size (b K j : ℕ) : size b K (Nat.clog 2 j) = wiresCount b K j :=
  Fin.equiv_iff_eq.mp ⟨labels b K j⟩

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived State
section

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
    transport (labels b K j) (initial v) = QueryPhysical.state v := by
  simp only [QueryPhysical.state,initial,map_sum,map_smul,transport_ket]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← labels_read,Function.comp_assoc]
  simp

theorem label_norm (v : Sections b K j) : ‖initial v‖ = ‖QueryPhysical.state v‖ := by
  rw [← labels_state,LinearIsometryEquiv.norm_map]

theorem logical_room (h : size b K (Nat.clog 2 j) ≤ N) : wiresCount b K j ≤ N :=
  (labels_size b K j).symm.trans_le h

def labelWires (h : size b K (Nat.clog 2 j) ≤ N) : Equiv.Perm (Fin N) :=
  padWires (labels b K j) (N-size b K (Nat.clog 2 j)) (Nat.add_sub_of_le h)
    ((congrArg (· + (N-size b K (Nat.clog 2 j))) (labels_size b K j).symm).trans
      (Nat.add_sub_of_le h))

def logical (h : size b K (Nat.clog 2 j) ≤ N) (F : Circuit N) :=
  relabel (labelWires (j:=j) h) F

theorem logical_length (h : size b K (Nat.clog 2 j) ≤ N) (F : Circuit N) :
    (logical (j:=j) h F).length = F.length := relabel_length _ _

theorem logical_inverse (h : size b K (Nat.clog 2 j) ≤ N) (F : Circuit N) :
    dagger (logical (j:=j) h F) = logical (j:=j) h (dagger F) := route_reverse _ _

theorem logical_defect (h : size b K (Nat.clog 2 j) ≤ N) (F : Circuit N) (x y : Sections b K j) :
    ‖defect (logical (j:=j) h F) (logical_room h) (QueryPhysical.state x) (QueryPhysical.state y)‖ =
      ‖defect F h (initial x) (initial y)‖ := by
  rw [← labels_state,← labels_state,logical,labelWires]
  exact defect_norm _ _ _ _ h _ F _ _

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived Step
section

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
    size b K (Nat.clog 2 j) ≤ N := ha.choose

theorem arrived.logical_step {F : Circuit N} (ha : arrived F b K D j ε) :
    implements (logical (j:=j) ha.pad F) b K j D ε := by
  refine ⟨logical_room ha.pad,?_⟩
  rintro _ _ ⟨v,hv,rfl,rfl⟩
  rw [logical_inverse,logical_defect,logical_defect,state_pulse,mul_comm,← label_norm]
  exact ha.choose_spec v hv

theorem implements.weaken {F : Circuit N}
    (h : implements F b K j D ε) (he : ε ≤ δ) : implements F b K j D δ := by
  obtain ⟨hw,h⟩ := h
  refine ⟨hw,fun x y hxy => ?_⟩
  exact ⟨(h x y hxy).1.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)),
    (h x y hxy).2.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

theorem implements.compiles {F : Circuit N} (h : implements F b K j D δ)
    (hf : Billed lib F g l) (hw : N-wiresCount b K j ≤ B)
    (hg : g ≤ B) (hq : squares l ≤ B) (hl : ∀ a ∈ l, (a:ℝ) ≤ H₀) :
    Compiles lib (digitalStep b K j D) B H₀ δ := by
  obtain ⟨hp,he⟩ := h
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_sub_cancel_left] at hw
  refine ⟨a,hw,F,g,hg,l,hq,hl,hf,?_⟩
  intro x y hxy
  have hx := (he x y hxy).1
  rw [defect,ReachPad_add] at hx
  exact hx

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived Parts
section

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
    (hf : Billed lib F g l) (e : Equiv.Perm (Fin N)) : Billed lib (relabel e F) g l := by
  induction hf with
  | gates V => rw [← relabel_length e V]; exact .gates _
  | call h => exact .call (hc h e)
  | seq _ _ h₁ h₂ =>
    rw [relabel,List.map_append]
    exact .seq h₁ h₂

theorem parts_close (Z : Circuit s) (a d : ℕ) : closesUnderWires (Visit.parts Z a d) := by
  rintro m t V ⟨rfl,h|h⟩ e
  · exact ⟨rfl,.inl (.rename e h)⟩
  exact ⟨rfl,.inr (.rename e h)⟩

theorem arrived.labeled {F : Circuit N} (h : arrived F b K D j ε)
    (hf : Billed lib F g l) (hr : Billed lib (dagger F) g l) (hc : closesUnderWires lib) :
    let G := logical (j:=j) h.pad F
    G.length = F.length ∧ Billed lib G g l ∧ Billed lib (dagger G) g l ∧
      implements G b K j D ε := by
  intro G
  refine ⟨logical_length h.pad F,relabel_trace hc hf _,?_,h.logical_step⟩
  rw [show G = logical (j:=j) h.pad F from rfl,logical_inverse]
  exact relabel_trace hc hr _

theorem arrived.compile_stable {F : Circuit N} (h : arrived F b K D j ε)
    (hf : Billed lib F g l) (hr : Billed lib (dagger F) g l) (hc : closesUnderWires lib)
    (hw : N-wiresCount b K j ≤ B) (hg : g ≤ B)
    (hq : squares l ≤ B) (hl : ∀ a ∈ l, (a:ℝ) ≤ H₀) (he : ε ≤ δ) :
    Compiles lib (digitalStep b K j D) B H₀ δ := by
  obtain ⟨_,hf',_,hs⟩ := h.labeled hf hr hc
  exact (hs.weaken he).compiles hf' hw hg hq hl

theorem arrived.compile_parts {F : Circuit N} (h : arrived F b K D j ε)
    (hf : Billed (Visit.parts Z a d) F g l) (hr : Billed (Visit.parts Z a d) (dagger F) g l)
    (hw : N-wiresCount b K j ≤ B) (hg : g ≤ B)
    (hq : squares l ≤ B) (hl : ∀ t ∈ l, (t:ℝ) ≤ H₀) (he : ε ≤ δ) :
    Compiles (Visit.parts Z a d) (digitalStep b K j D) B H₀ δ :=
  h.compile_stable hf hr (parts_close Z a d) hw hg hq hl he

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived Swaps
section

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

theorem transposition_cost (i j : Fin n) : (transposition i j).length ≤ 1 := by
  unfold transposition
  split <;> simp

theorem transposition_run (i j : Fin n) (x : Bits n) :
    run (transposition i j) (ket x) = ket (x ∘ Equiv.swap i j) := by
  by_cases h : i = j
  · subst j
    rw [transposition,dif_pos rfl,Equiv.swap_self]
    rfl
  rw [transposition,dif_neg h]
  let e := BinaryQFT.localLayout (BinaryQFT.pair i j h)
  have hi : e (.inl 0) = i := BinaryQFT.layout_active _ _
  have hj : e (.inl 1) = j := BinaryQFT.layout_active _ _
  apply Toffoli.extend_perm e Reach.flipTwo x (x ∘ Equiv.swap i j)
  have h₁ : (splitBits e (x ∘ Equiv.swap i j)).1 = (splitBits e x).1 := by
    funext u
    have hn : e (.inr u) ≠ i := fun hx => Sum.inr_ne_inl (e.injective (hx.trans hi.symm))
    have hm : e (.inr u) ≠ j := fun hx => Sum.inr_ne_inl (e.injective (hx.trans hj.symm))
    rw [splitBits_inactive,splitBits_inactive,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hn hm]
  have h₂ : (splitBits e (x ∘ Equiv.swap i j)).2 = Reach.flipTwo (splitBits e x).2 := by
    funext u
    fin_cases u
    · change x (Equiv.swap i j (e (.inl 0))) = x (e (.inl 1))
      rw [hi,hj,Equiv.swap_apply_left]
    · change x (Equiv.swap i j (e (.inl 1))) = x (e (.inl 0))
      rw [hi,hj,Equiv.swap_apply_right]
  exact Sigma.ext h₁ (heq_of_eq h₂)

noncomputable def swapList : List (Fin n) → Equiv.Perm (Fin n) → Circuit n
  | [],_ => []
  | i::is,e => transposition (e i) i ++ swapList is (e.trans (Equiv.swap (e i) i))

theorem swapList_cost (is : List (Fin n)) (e : Equiv.Perm (Fin n)) :
    (swapList is e).length ≤ is.length := by
  induction is generalizing e with
  | nil => simp [swapList]
  | cons i is ih =>
    rw [swapList,List.length_append,List.length_cons,Nat.add_comm is.length]
    exact Nat.add_le_add (transposition_cost _ _) (ih _)

theorem swapList_run (is : List (Fin n)) (e : Equiv.Perm (Fin n))
    (he : ∀ i, i ∉ is → e i = i) (x : Bits n) : run (swapList is e) (ket x) = ket (x ∘ e) := by
  induction is generalizing e x with
  | nil =>
    exact congrArg ket (funext fun i => congrArg x (he i (by simp)).symm)
  | cons i is ih =>
    have hr : ∀ j, j ∉ is → e.trans (Equiv.swap (e i) i) j = j := by
      intro j hj
      by_cases h : j = i
      · subst j
        exact Equiv.swap_apply_left _ _
      have hj' := he j (by simp [h,hj])
      have hd : j ≠ e i := fun e' => h (e.injective (hj'.trans e'))
      rw [Equiv.trans_apply,hj']
      exact Equiv.swap_apply_of_ne_of_ne hd h
    rw [swapList,run_append,transposition_run,ih _ hr]
    apply congrArg ket
    funext j
    simp

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived Adapter
section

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
    (adapter (j:=j) h).length ≤ size b K (Nat.clog 2 j) := by
  rw [adapter,extend_length]
  exact (swapList_cost _ _).trans_eq (List.length_finRange.trans (labels_size b K j).symm)

theorem padded_read (e : n = m) (hn : n ≤ N) (hm : m ≤ N) (x : Bits m) :
    ReachPad hn (ket (x ∘ finCongr e)) = ReachPad hm (ket x) := by subst m; rfl

theorem adapter_basis (h : size b K (Nat.clog 2 j) ≤ N) (c : Controls b K) (w : Word (K+K) j) :
    run (adapter (j:=j) h) (ReachPad (logical_room h) (ket (code (c,w)))) =
      ReachPad h (ket (compact c w)) := by
  rw [adapter,extend_action,swapList_run _ _ (by simp),labelPermutation,Equiv.coe_trans,
    ← Function.comp_assoc,labels_read,padded_read]

theorem adapter_run (h : size b K (Nat.clog 2 j) ≤ N) (v : Sections b K j) :
    run (adapter (j:=j) h) (ReachPad (logical_room h) (QueryPhysical.state v)) =
      ReachPad h (initial v) := by
  simp only [QueryPhysical.state,initial,map_sum,map_smul]
  exact Finset.sum_congr rfl fun x _ =>
    congrArg (fun u => v x.1 x.2 • u) (adapter_basis h x.1 x.2)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived Compile
section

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
      Billed lib G k l ∧ Billed lib (dagger G) k l ∧ implements G b K j D ε := by
  intro W G k
  refine ⟨adapter_length h.pad,?_,paid W hf,?_,logical_room h.pad,?_⟩
  · rw [show G = wrap W F from rfl,wrap,List.length_append,List.length_append,dagger_cost]
  · rw [show G = wrap W F from rfl,adjoint]
    exact paid W hr
  rintro _ _ ⟨v,hv,rfl,rfl⟩
  have e := fun x : Sections b K j => adapter_run h.pad x
  rw [show G = wrap W F from rfl,adjoint,exact_defect W F (e v) (e _),
    exact_defect W (dagger F) (e _) (e v),state_pulse,mul_comm,← label_norm]
  exact h.choose_spec v hv

theorem arrived.compiles {F : Circuit N} (h : arrived F b K D j ε)
    (hf : Billed lib F g l) (hr : Billed lib (dagger F) g l)
    (hw : N-wiresCount b K j ≤ B) (hg : g+2*size b K (Nat.clog 2 j) ≤ B)
    (hq : squares l ≤ B) (hl : ∀ t ∈ l, (t:ℝ) ≤ H₀) (he : ε ≤ δ) :
    Compiles lib (digitalStep b K j D) B H₀ δ := by
  obtain ⟨hw',_,hf',_,hs⟩ := h.adapted hf hr
  exact (hs.weaken he).compiles hf' hw (by omega) hq hl

theorem arrived.compile_budget {F : Circuit N} (h : arrived F b K D j ε)
    (hf : Billed lib F g l) (hr : Billed lib (dagger F) g l)
    (hw : N ≤ B) (hg : g+2*N ≤ B)
    (hq : squares l ≤ B) (hl : ∀ t ∈ l, (t:ℝ) ≤ H₀) (he : ε ≤ δ) :
    Compiles lib (digitalStep b K j D) B H₀ δ :=
  h.compiles hf hr ((Nat.sub_le _ _).trans hw)
    ((Nat.add_le_add_left (Nat.mul_le_mul_left 2 h.pad) g).trans hg) hq hl he

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived Native
section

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
    code (c,v) ∘ dictionary b K j = nativeCode c v := by
  rw [code_join,show code c = join (code c.1) (join (code c.2.1) (code c.2.2)) by
    rw [← code_join,← code_join]]
  erw [dictionary,join_order,join_order,join_order,wordLabels_apply,maskLabels_apply]
  rfl

def header (b K j : ℕ) : Fin (size b K (Nat.clog 2 j)) ≃ Fin (nativeWidth b K j) :=
  clockSwap (2*b+4) ((K+K)*1) ((K+K)*Nat.clog 2 j)

theorem header_read (c : Controls b K) (v : Word (K+K) j) :
    nativeCode c v ∘ header b K j = compact c v :=
  clockSwap_read _ _ _ _

def nativeState (v : Sections b K j) : Space (nativeWidth b K j) :=
  ∑ z : Controls b K × Word (K+K) j, v z.1 z.2 • ket (nativeCode z.1 z.2)

theorem dictionary_state (v : Sections b K j) :
    transport (dictionary b K j) (nativeState v) = QueryPhysical.state v := by
  simp only [QueryPhysical.state,nativeState,map_sum,map_smul,transport_ket]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← dictionary_read,Function.comp_assoc]
  simp

theorem header_state (v : Sections b K j) :
    transport (header b K j) (initial v) = nativeState v := by
  simp only [nativeState,initial,map_sum,map_smul,transport_ket]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← header_read,Function.comp_assoc]
  simp

def nativeStep (b K j D : ℕ) (x y : Space (nativeWidth b K j)) :=
  digitalStep b K j D (transport (dictionary b K j) x) (transport (dictionary b K j) y)

theorem nativeStep_iff {x y : Space (nativeWidth b K j)} :
    nativeStep b K j D x y ↔
      ∃ v : Sections b K j, Supported D v ∧ x = nativeState v ∧ y = nativeState (pulse D digital v) := by
  constructor
  · rintro ⟨v,hv,hx,hy⟩
    exact ⟨v,hv,(transport (dictionary b K j)).injective (hx.trans (dictionary_state v).symm),
      (transport (dictionary b K j)).injective (hy.trans (dictionary_state _).symm)⟩
  rintro ⟨v,hv,rfl,rfl⟩
  exact ⟨v,hv,dictionary_state v,dictionary_state _⟩

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived Binary
section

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

theorem header_size (b K j : ℕ) : size b K (Nat.clog 2 j) = nativeWidth b K j :=
  Fin.equiv_iff_eq.mp ⟨header b K j⟩

def headerWires (h : size b K (Nat.clog 2 j) ≤ N) : Equiv.Perm (Fin N) :=
  padWires (header b K j) (N-size b K (Nat.clog 2 j)) (Nat.add_sub_of_le h)
    ((congrArg (· + (N-size b K (Nat.clog 2 j))) (header_size b K j).symm).trans
      (Nat.add_sub_of_le h))

def nativeOrder (h : size b K (Nat.clog 2 j) ≤ N) (F : Circuit N) :=
  relabel (headerWires (j:=j) h) F

def headerAddr (b : ℕ) := suffix (1+(2*b+4)) (flip 1 (2*b+4))

theorem header_addr (b K j : ℕ) : exactAddr (headerAddr b) (header b K j) := by
  let n := 2*b+4
  let m := (K+K)*1
  let a := (K+K)*Nat.clog 2 j
  have he : exactAddr (suffix (1+n) (flip 1 n))
      ((RowMove.combine (exchange 1 n) (Equiv.refl (Fin m))).trans (finCongr (Nat.add_assoc n 1 m))) :=
    fun i => lift_addr (flip_addr 1 n) m i
  have hp := lift_addr he a
  intro i
  let k := finCongr (show 1+(n+(m+a)) = ((1+n)+m)+a by omega) i
  have hk := hp k
  rw [suffix] at hk
  by_cases h : k.val < 1+n+m
  · rw [if_pos h] at hk
    exact hk
  rw [if_neg h] at hk
  have h' : ¬ k.val < 1+n := by omega
  exact (show suffix (1+n) (flip 1 n) k.val = k.val from if_neg h').trans hk

theorem headerWires_addr (h : size b K (Nat.clog 2 j) ≤ N) :
    exactAddr (headerAddr b) (headerWires (j:=j) h) := by
  have hp := pad_addr (header_addr b K j) (Nat.add_sub_of_le h)
    ((congrArg (· + (N-size b K (Nat.clog 2 j))) (header_size b K j).symm).trans
      (Nat.add_sub_of_le h))
  intro i
  have hh := hp i
  by_cases hx : i.val < size b K (Nat.clog 2 j)
  · rw [suffix,if_pos hx] at hh
    exact hh
  rw [suffix,if_neg hx] at hh
  exact (show headerAddr b i.val = i.val from if_neg
    (show ¬i.val < 1+(2*b+4) by unfold size at hx; omega)).trans hh

theorem headerAddr_fast (hi : Fast I) : computes (fun z => headerAddr (I z)) :=
  suffix_fast (fadd (fast_const 1) (fadd (fmul (fast_const 2) hi) (fast_const 4)))
    (flip_fast (fast_const 1) (fadd (fmul (fast_const 2) hi) (fast_const 4)))

theorem generated_order {F : ∀ z, Circuit (S z)}
    (hi : Fast I) (hs : Fast S) (hw : ∀ z, size (I z) (J z) (Nat.clog 2 (T z)) ≤ S z)
    (hf : Generation.Uniform parameters S F) :
    let G := fun z => nativeOrder (j:=T z) (hw z) (F z)
    Generation.Uniform parameters S G ∧
    Generation.Uniform parameters S (fun z => dagger (G z)) := by
  intro G
  have hg : Generation.Uniform parameters S G :=
    Stripe.uniform (fun z => headerWires (j:=T z) (hw z))
      (fun z => headerAddr (I z)) (headerAddr_fast hi)
      (fun z => headerWires_addr (j:=T z) (hw z)) hs hf
  exact ⟨hg,TMAdjoint.uniform_dagger hg⟩

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived Physical
section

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

theorem canonical_room (h : size b K (Nat.clog 2 j) ≤ N) : nativeWidth b K j ≤ N :=
  (header_size b K j).symm.trans_le h

theorem native_defect (h : size b K (Nat.clog 2 j) ≤ N) (F : Circuit N) (x y : Sections b K j) :
    ‖defect (nativeOrder (j:=j) h F) (canonical_room h) (nativeState x) (nativeState y)‖ =
      ‖defect F h (initial x) (initial y)‖ := by
  rw [← header_state,← header_state,nativeOrder,headerWires]
  exact PulseRoutePlace.defect_norm _ _ _ _ h _ F _ _

theorem native_norm (v : Sections b K j) : ‖nativeState v‖ = ‖QueryPhysical.state v‖ := by
  rw [← dictionary_state,LinearIsometryEquiv.norm_map]

theorem arrived.native_works {F : Circuit N} (ha : arrived F b K D j ε) :
    nativeWorks (nativeOrder (j:=j) ha.pad F) b K j D ε := by
  refine ⟨canonical_room ha.pad,?_⟩
  intro x y hxy
  obtain ⟨v,hv,rfl,rfl⟩ := nativeStep_iff.mp hxy
  rw [show dagger (nativeOrder (j:=j) ha.pad F) = nativeOrder (j:=j) ha.pad (dagger F)
      from route_reverse _ _,native_defect,native_defect,native_norm,native_norm,state_pulse,
      mul_comm,← label_norm]
  exact ha.choose_spec v hv

theorem arrived.native_paid {F : Circuit N} (h : arrived F b K D j ε)
    (hf : Billed lib F g l) (hr : Billed lib (dagger F) g l) (hc : closesUnderWires lib) :
    let G := nativeOrder (j:=j) h.pad F
    G.length = F.length ∧ Billed lib G g l ∧ Billed lib (dagger G) g l ∧
      nativeWorks G b K j D ε := by
  intro G
  refine ⟨relabel_length _ _,relabel_trace hc hf _,?_,h.native_works⟩
  rw [show G = nativeOrder (j:=j) h.pad F from rfl,nativeOrder,route_reverse]
  exact relabel_trace hc hr _

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Vacua Print Clock Spectator
section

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
    (clockSpectator A C a dual M z V).length = V.length := by
  erw [clockSpectator,beside,place_length,clockTape_length]

theorem clockSpectator_action (a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ)
    {V : Circuit (Timed.clock A C (input z))} {t : Bits (Timed.clock A C (input z))}
    (hv : run V (ket (zeros _)) = ket t) :
    run (clockSpectator A C a dual M z V) (ket (zeros _)) =
      ket (join (zeros (M z)) (clockReady A C a dual (input z) t)) :=
  clock_left (M z) (clockTape_action a dual (input z) hv)

theorem clockSpectator_uniform (a : ℝ) (dual : Bool) (M : ℕ → ℕ)
    {Z : ℕ → ℕ} (hZ : Fast Z) (hM : Fast (fun i => M (Z i)))
    {V : ∀ i, Circuit (Timed.clock A C (input (Z i)))} (hv : Uniform parameters _ V) :
    Uniform parameters _ (fun i => clockSpectator A C a dual M (Z i) (V i)) := by
  have hX := input_fast.comp hZ
  exact RowMove.beside_uniform hM ((Port.cmd_fast A C a dual).comp hX)
    (clockTape_uniform a dual hX hv)

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end
