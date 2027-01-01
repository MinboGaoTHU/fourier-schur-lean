import FourierSchur.PulseCircuits.MaskedDock
import FourierSchur.AlphabetCircuits.ScheduleTM
import FourierSchur.AlphabetCircuits.ClockFan
import FourierSchur.PulseCircuits.VariableSites

-- Pulse Slot Masked Letter
section

/-! Little-endian payload below the set bit, with occupancy and scratch above it. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open PulseGrid (addressBits address_number number_fin letter_at set₁_entry set₂_entry)
open BitCircuit (code)
open BinaryQFT (number number_injective)
open PulseRoutePlace (run_relabel transport_apply transport_ket)
variable {i h : Fin (2^p)} {j r : Fin (2^w)}

def payload (i : Fin (2^p)) (j : Fin (2^w)) : Bits (p+w) :=
  addressBits (pow_add (2:ℕ) p w).symm (finProdFinEquiv (i,j))

def char (s : Bool) (i : Fin (2^p)) (j : Fin (2^w)) : CharAt p w :=
  HaarLoops.letterIndex (high s,i,j)

theorem represented (x : CharAt p w) :
    ∃ (s : Bool) (i : Fin (2^p)) (j : Fin (2^w)), x = char s i j := by
  obtain ⟨⟨s,y⟩,rfl⟩ := (finProdFinEquiv (m:=2) (n:=2^p*2^w)).surjective x
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m:=2^p) (n:=2^w)).surjective y
  fin_cases s
  · exact ⟨false,i,j,rfl⟩
  · exact ⟨true,i,j,rfl⟩

theorem field_eq (x y : Bits n) (s t : Bool) :
    field x s = field y t ↔ s = t ∧ x = y := by
  change pack (flat n 1) (fun _ => s) x = pack (flat n 1) (fun _ => t) y ↔ _
  rw [pack_eq]
  exact and_congr ⟨fun e => congrFun e 0,fun e => by rw [e]⟩ Iff.rfl

theorem p_eq (i h : Fin (2^p)) (j r : Fin (2^w)) :
    payload i j = payload h r ↔ i = h ∧ j = r := by
  rw [payload,payload,Equiv.apply_eq_iff_eq,Equiv.apply_eq_iff_eq,Prod.mk.injEq]

theorem lane_char (s : Bool) (i : Fin (2^p)) (j : Fin (2^w)) :
    code (char s i j) ∘ low p w = field (payload i j) s := by
  apply number_injective
  change number (code _ ∘ finCongr _) =
    number (pack (flat (p+w) 1) (fun _ => s) (payload i j))
  erw [OriginalAlphabet.VacuumGrid.number_rename,number_fin,MPSCoordinates.number_pair,
    payload,address_number,pow_add,BinaryQFT.number_cons]
  simp [char,HaarLoops.letterIndex,high,BinaryQFT.number,finProdFinEquiv]

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Pulse Slot Masked Kernel
section

/-! Matrix entries in physical order. The saved set wire can be erased even in a superposition of letters. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open PulseGrid (addressBits address_number number_fin letter_at set₁_entry set₂_entry)
open BitCircuit (code)
open BinaryQFT (number number_injective)
open PulseRoutePlace (run_relabel transport_apply transport_ket)
variable {i h : Fin (2^p)} {j r : Fin (2^w)}

open PulseGrid (letterCircuit)
abbrev base (p w : ℕ) (a : Bool) :=
  letterCircuit (b:=p) (t:=w) rfl rfl a

theorem flags_eq (o s v t : Bool) : flags v t = flags o s ↔ t = s ∧ v = o := by
  rw [flags,flags,field_eq]
  exact and_congr Iff.rfl ⟨fun e => congrFun e 0,fun e => by rw [e]⟩

theorem high_eq (s t : Bool) : high t = high s ↔ t = s := by
  cases s <;> cases t <;> decide

theorem renamed (x z : CharAt p w) (a : Bool) :
    run (Ma.letter p w a) (ket (code x ∘ low p w)) (code z ∘ low p w) =
      run (base p w a) (ket (code x)) (code z) := by
  have hx : ket (code x ∘ low p w) = PulseRoutePlace.transport (Ma.resize p w) (ket (code x)) :=
    (transport_ket (Ma.resize p w) (code x)).symm
  have he : (code z ∘ low p w) ∘ Ma.resize p w = code z := by
    funext j; rfl
  erw [Ma.letter,hx,run_relabel,transport_apply,he]

theorem walsh_entry (i h : Fin (2^p)) (j r : Fin (2^w)) (s t : Bool) :
    run (Ma.letter p w true) (ket (field (payload i j) s)) (field (payload h r) t) =
      if r = j then if t = s then if high t = 0 then if h = i then 1 else 0
        else FockCoupling.walsh h i else 0 else 0 := by
  erw [← lane_char,← lane_char,renamed,base,char,char,letter_at,set₂_entry]
  simp only [high_eq]

def weave (p w : ℕ) := latch (p+w) ++ block p w ++ dagger (latch (p+w))

theorem weave_entry (i h : Fin (2^p)) (j r : Fin (2^w)) (s t o v : Bool) :
    run (weave p w) (ket (cell (payload i j) s o false)) (cell (payload h r) t v false) =
      if v = o then if o then
        run (base p w true) (ket (code (char s i j))) (code (char t h r))
      else if t = s ∧ h = i ∧ r = j then 1 else 0 else 0 := by
  rw [weave,run_append,run_append,run_dagger,ket_conjugate _ _ _ _ _ _
      (latch_run _ _ _) (latch_run _ _ _),block_entry,walsh_entry]
  simp only [flags_eq]
  erw [base,char,char,letter_at,set₂_entry]
  simp only [high_eq]
  by_cases hv : v = o
  · subst v
    cases o
    · simp only [Bool.false_and,Bool.false_eq_true,if_false,if_true,and_true,
        show high false = 0 by rfl]
      split_ifs <;> first | rfl | grind
    simp only [Bool.true_and,if_true,and_true]
    split_ifs <;> rfl
  simp [hv]

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Pulse Slot Masked Action
section

/-! Masked local implementation of both physical basis changes with one initialized scratch bit. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open PulseGrid (addressBits address_number number_fin letter_at set₁_entry set₂_entry)
open BitCircuit (code)
open BinaryQFT (number number_injective)
open PulseRoutePlace (run_relabel transport_apply transport_ket)
variable {i h : Fin (2^p)} {j r : Fin (2^w)}

theorem toggle_entry (i h : Fin (2^p)) (j r : Fin (2^w)) (s t o v : Bool) :
    run (toggle (p+w)) (ket (cell (payload i j) s o false)) (cell (payload h r) t v false) =
      if v = o then if o then
        run (base p w false) (ket (code (char s i j))) (code (char t h r))
      else if t = s ∧ h = i ∧ r = j then 1 else 0 else 0 := by
  rw [toggle_run]
  erw [base,char,char,letter_at,set₁_entry]
  simp only [high_eq,ket,EuclideanSpace.single_apply,cell,field_eq,p_eq]
  cases o <;> cases s <;> cases t <;> simp <;> split_ifs <;> first | rfl | grind

def localGate (p w : ℕ) (a : Bool) : Circuit (p+w+3) :=
  if a then weave p w else toggle (p+w)

def mark (x : CharAt p w) (o : Bool) : Bits (p+w+3) :=
  field (field (code x ∘ low p w) o) false

theorem mark_char (i : Fin (2^p)) (j : Fin (2^w)) (s o : Bool) :
    mark (char s i j) o = cell (payload i j) s o false := by
  unfold mark cell
  erw [lane_char]

theorem char_eq (i h : Fin (2^p)) (j r : Fin (2^w)) (s t : Bool) :
    char t h r = char s i j ↔ t = s ∧ h = i ∧ r = j := by
  simp only [char,HaarLoops.letterIndex,Equiv.apply_eq_iff_eq,Prod.mk.injEq,high_eq]

theorem local_entry (x y : CharAt p w) (a o v : Bool) :
    run (localGate p w a) (ket (mark x o)) (mark y v) =
      if v = o then if o then run (base p w a) (ket (code x)) (code y)
        else ket (code x) (code y) else 0 := by
  obtain ⟨s,i,j,rfl⟩ := represented x
  obtain ⟨t,h,r,rfl⟩ := represented y
  rw [mark_char,mark_char]
  have he : ket (code (char s i j)) (code (char t h r)) =
      if t = s ∧ h = i ∧ r = j then 1 else 0 := by
    simp [ket,BitCircuit.Encoding.inj.eq_iff,char_eq]
  rw [he]
  cases a
  · exact toggle_entry _ _ _ _ _ _ _ _
  · exact weave_entry _ _ _ _ _ _ _ _

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Pulse Slot Masked Print
section

/-! A single binary printer for the controlled Walsh and the controlled set flip. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open TMAdjoint (uniform_append uniform_dagger)
open OriginalAlphabet (Rewire.uniform)
open OriginalAlphabet.PulseAddress (guard guard_uniform)
open SmallUniform (uniform_triple binary_k)
variable {N P W S : ℕ → ℕ} {A : ℕ → Bool}

theorem latch_uniform (hn : Fast N) :
    Uniform parameters (fun i => N i+3) (fun i => latch (N i)) := by
  have hw := fadd hn (fast_const 3)
  have ho := fadd hn (fast_const 1)
  have hs := fadd hn (fast_const 2)
  have h₁ := Binary.cnot_uniform (i:=fun i => topBit (N i)) (j:=fun i => savedBit (N i))
    hw hn hs (fun _ => ts _)
  have h₂ := Binary.cnot_uniform (i:=fun i => savedBit (N i)) (j:=fun i => topBit (N i))
    hw hs hn (fun _ => (ts _).symm)
  have h₃ := uniform_triple (i:=fun i => activeBit (N i)) (j:=fun i => savedBit (N i))
    (k:=fun i => topBit (N i)) hw ho hs hn
    (fun _ => as' _) (fun _ => at' _) (fun _ => (ts _).symm)
  exact uniform_append (uniform_append h₁ h₂) h₃

theorem toggle_uniform (hn : Fast N) :
    Uniform parameters (fun i => N i+3) (fun i => toggle (N i)) :=
  Binary.cnot_uniform (i:=fun i => activeBit (N i)) (j:=fun i => topBit (N i))
    (fadd hn (fast_const 3)) (fadd hn (fast_const 1)) hn (fun _ => at' _)

theorem block_uniform (hp : Fast P) (hw : Fast W) :
    Uniform parameters (fun i => P i+W i+3) (fun i => block (P i) (W i)) := by
  have h := Ma.Print.uniform (fast_const 1) hp hw (fast_const true)
  exact OriginalAlphabet.Rewire.uniform h (fun i => dock (P i+W i+1)) id
    (binary_k _) _ (fadd (fadd hp hw) (fast_const 3)) (fun _ => rfl)
    (fun _ i => i) (fast_id (α:=ℕ × ℕ)).snd (fun _ _ => rfl)

theorem weave_uniform (hp : Fast P) (hw : Fast W) :
    Uniform parameters (fun i => P i+W i+3) (fun i => weave (P i) (W i)) :=
  let h := latch_uniform (fadd hp hw)
  uniform_append (uniform_append h (block_uniform hp hw)) (uniform_dagger h)

theorem local_uniform (hp : Fast P) (hw : Fast W) (ha : Fast A) :
    Uniform parameters (fun i => P i+W i+3) (fun i => localGate (P i) (W i) (A i)) := by
  have hn := fadd hp hw
  have hf := fadd hn (fast_const 3)
  have hh := uniform_append (guard_uniform ha hf (weave_uniform hp hw))
    (guard_uniform ha.not hf (toggle_uniform hn))
  convert hh using 1
  funext i
  unfold localGate OriginalAlphabet.PulseAddress.guard
  cases e : A i <;> simp [e]

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Pulse Slot Masked Bank
section

/-! The circuit price and the generator both use K physical slots, including unoccupied letters. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (width code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open OriginalAlphabet.ClockLift (Stripe.merge Stripe.joined)
variable {N P W S : ℕ → ℕ} {A E : ℕ → Bool}

def cost (p : ℕ) (a : Bool) := if a then p+14 else 1

theorem count (p w : ℕ) (a : Bool) : (localGate p w a).length = cost p a := by
  cases a
  · rfl
  change (weave p w).length = p+14
  erw [weave,List.length_append,List.length_append,dagger_cost,block,place_length,Ma.count]
  have h : (latch (p+w)).length = 7 := rfl
  simp only [h,if_true,one_mul]
  omega

def line (K p w : ℕ) (a : Bool) := bank (fun _ : Fin K => localGate p w a)

theorem line_cost (K p w : ℕ) (a : Bool) : (line K p w a).length = K*cost p a := by
  have he := count p w a
  have h := length_bank (fun _ : Fin K => localGate p w a) (fun _ => ⟨he.ge,he.le⟩)
  exact le_antisymm h.2 h.1

theorem line_uniform (hn : ∀ i, 0 < N i) (hN : Fast N) (hp : Fast P) (hw : Fast W)
    (ha : Fast A) :
    Uniform parameters (fun i => N i*(P i+W i+3)) (fun i => line (N i) (P i) (W i) (A i)) := by
  apply OriginalAlphabet.PulseAddress.Bank.uniform
    (D:=fun i _ => localGate (P i) (W i) (A i)) hn hN (fadd (fadd hp hw) (fast_const 3))
  · exact SmallUniform.uniform_reindex (local_uniform hp hw ha) TMPair.unpair.fst
  intro i _
  rw [count,cost]
  split <;> omega

def enable (K p w : ℕ) (a e : Bool) : Circuit (K*(p+w+3)) := if e then line K p w a else []

theorem enable_uniform (hn : ∀ i, 0 < N i) (hN : Fast N) (hp : Fast P) (hw : Fast W)
    (ha : Fast A) (he : Fast E) :
    Uniform parameters (fun i => N i*(P i+W i+3))
      (fun i => enable (N i) (P i) (W i) (A i) (E i)) :=
  guard_uniform he (fmul hN (fadd (fadd hp hw) (fast_const 3))) (line_uniform hn hN hp hw ha)

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Pulse Slot Masked Compare
section

/-! Compare to the abstract circuit on every pair of basis vectors. Inactive payloads are arbitrary. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (width code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open OriginalAlphabet.ClockLift (Stripe.merge Stripe.joined)
variable {N P W S : ℕ → ℕ} {A E : ℕ → Bool}

def strip (x : Initial p w K) : Bits (K*(p+w+3)) :=
  (GridTensorCore.read (OriginalAlphabet.Hot.rows K (p+w+3))).symm (fun i => mark (x.2 i) (x.1 i))

theorem read_strip (x : Initial p w K) (i : Fin K) :
    GridTensorCore.read (OriginalAlphabet.Hot.rows K (p+w+3)) (strip x) i =
      mark (x.2 i) (x.1 i) := by rw [strip,Equiv.apply_symm_apply]

theorem compare_line (x y : Initial p w K) (a : Bool)
    {C : Circuit (width (Initial p w K))}
    (hc : gated K (2*(2^p*2^w)) (base p w a) C) :
    run (line K p w a) (ket (strip x)) (strip y) = run C (ket (code x)) (code y) := by
  erw [← OriginalAlphabet.product_ket (OriginalAlphabet.Hot.rows K (p+w+3)) (strip x),
    line,run_bank,state_at,gate_entry hc x.1 y.1 x.2 y.2]
  simp only [read_strip,local_entry]
  by_cases h : y.1 = x.1
  · simp [h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [if_neg h]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [if_neg hi]

theorem mark_eq (x y : CharAt p w) (o v : Bool) :
    mark x o = mark y v ↔ o = v ∧ x = y := by
  have h : (code x ∘ low p w) = (code y ∘ low p w) ↔ x = y :=
    ⟨fun e => Encoding.inj ((low p w).surjective.injective_comp_right e),by rintro rfl; rfl⟩
  simp only [mark,field_eq,true_and]
  exact and_congr Iff.rfl h

theorem strip_inj : Function.Injective (strip (K:=K) (p:=p) (w:=w)) := by
  intro x y h
  have ht (i : Fin K) : x.1 i = y.1 i ∧ x.2 i = y.2 i := by
    rw [← mark_eq,← read_strip,← read_strip,h]
  exact Prod.ext (funext fun i => (ht i).1) (funext fun i => (ht i).2)

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Pulse Slot Masked Pair
section

/-! Compare the complete pair, allowing either word to be selected. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (width code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open OriginalAlphabet.ClockLift (Stripe.merge Stripe.joined)
variable {N P W S : ℕ → ℕ} {A E : ℕ → Bool}

def pick (p w : ℕ) (a e : Bool) : Circuit (width (CharAt p w)) :=
  if e then base p w a else []

def realizes (K p w : ℕ) (a e : Bool) (C : Circuit (width (Initial p w K))) : Prop :=
  gated K (2*(2^p*2^w)) (pick p w a e) C ∧
    ∀ x y : Initial p w K, run (enable K p w a e) (ket (strip x)) (strip y) =
      run C (ket (code x)) (code y)

theorem available (K p w : ℕ) (a e : Bool) :
    ∃ C, realizes K p w a e C := by
  obtain ⟨C,hC,hc⟩ := gate K (2*(2^p*2^w)) (pick p w a e)
  refine ⟨C,hc,?_⟩
  intro x y
  cases e
  · have he : C = [] := List.length_eq_zero_iff.mp (by simpa [pick] using hC)
    subst C
    simp [enable,run,ket,strip_inj.eq_iff,Encoding.inj.eq_iff]
  exact compare_line x y a hc

def duo (K p w : ℕ) (a r : Bool) :=
  both (enable K p w a (!r)) (enable K p w a r)

def together (x : Pair p w K) := join (strip x.1) (strip x.2)

theorem duo_entry (a r : Bool) (x y : Pair p w K) {C D : Circuit (width (Initial p w K))}
    (hc : realizes K p w a (!r) C) (hd : realizes K p w a r D) :
    run (duo K p w a r) (ket (together x)) (together y) =
    run (both C D) (ket (code x)) (code y) := by
  rw [both_entry,hc.2 x.1 y.1 |>.symm,hd.2 x.2 y.2 |>.symm]
  exact PulseGrid.pair_coeff _ _ _ _ _ _

theorem duo_cost (K p w : ℕ) (a r : Bool) : (duo K p w a r).length = K*cost p a := by
  rw [duo,both,List.length_append,place_length,place_length]
  cases r <;> simp [enable,line_cost]

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Pulse Slot Masked Slot
section

/-! Consecutive masked letters on both sides of the source register. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (width code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open OriginalAlphabet.ClockLift (Stripe.merge Stripe.joined)
variable {N P W S : ℕ → ℕ} {A E : ℕ → Bool}

open OriginalAlphabet (dataSize dataWires pairIndex pairIndex_left pairIndex_right letterIndex)
open OriginalAlphabet (letterIndex_val)
open OriginalAlphabet.ClockLift

theorem source_left (x : Pair p w K) (i : Fin K) :
    GridTensorCore.read (OriginalAlphabet.Hot.rows (K+K) (p+w+2)) (words x)
      (left K K i) = lane x.1 i := by
  apply (letterIndex (digits_eq p w)).injective
  change (pairIndex K K (digits_eq p w) (words x)).1 i = _
  rw [words,Equiv.apply_symm_apply]
  apply Fin.ext
  rw [letterIndex_val,lane_number]

theorem source_right (x : Pair p w K) (i : Fin K) :
    GridTensorCore.read (OriginalAlphabet.Hot.rows (K+K) (p+w+2)) (words x)
      (right K K i) = lane x.2 i := by
  apply (letterIndex (digits_eq p w)).injective
  change (pairIndex K K (digits_eq p w) (words x)).2 i = _
  rw [words,Equiv.apply_symm_apply]
  apply Fin.ext
  rw [letterIndex_val,lane_number]

def cut (K n : ℕ) : Fin (K*n+K*n) ≃ Fin ((K+K)*n) :=
  finCongr (Nat.add_mul K K n).symm

theorem first_site (i : Fin K) (j : Fin n) :
    cut K n (left _ (K*n) (OriginalAlphabet.Hot.rows K n ⟨i,j⟩)) =
      OriginalAlphabet.Hot.rows (K+K) n ⟨left K K i,j⟩ := rfl

theorem second_site (i : Fin K) (j : Fin n) :
    cut K n (right (K*n) _ (OriginalAlphabet.Hot.rows K n ⟨i,j⟩)) =
      OriginalAlphabet.Hot.rows (K+K) n ⟨right K K i,j⟩ := by
  apply Fin.ext
  change K*n + (j.val+n*i.val) = j.val + n*(K+i.val)
  ring

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end
