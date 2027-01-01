import Reference.PulseCircuits.MaskedDock
import Reference.AlphabetCircuits.ScheduleTM
import Reference.AlphabetCircuits.ClockFan
import Reference.PulseCircuits.VariableSites

-- Pulse Slot Masked Letter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ∃ (s : Bool) (i : Fin (2^p)) (j : Fin (2^w)), x = char s i j := by sorry

theorem field_eq (x y : Bits n) (s t : Bool) :
    field x s = field y t ↔ s = t ∧ x = y := by sorry

theorem p_eq (i h : Fin (2^p)) (j r : Fin (2^w)) :
    payload i j = payload h r ↔ i = h ∧ j = r := by sorry

theorem lane_char (s : Bool) (i : Fin (2^p)) (j : Fin (2^w)) :
    code (char s i j) ∘ low p w = field (payload i j) s := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Pulse Slot Masked Kernel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem flags_eq (o s v t : Bool) : flags v t = flags o s ↔ t = s ∧ v = o := by sorry

theorem high_eq (s t : Bool) : high t = high s ↔ t = s := by sorry

theorem renamed (x z : CharAt p w) (a : Bool) :
    run (Ma.letter p w a) (ket (code x ∘ low p w)) (code z ∘ low p w) =
      run (base p w a) (ket (code x)) (code z) := by sorry

theorem walsh_entry (i h : Fin (2^p)) (j r : Fin (2^w)) (s t : Bool) :
    run (Ma.letter p w true) (ket (field (payload i j) s)) (field (payload h r) t) =
      if r = j then if t = s then if high t = 0 then if h = i then 1 else 0
        else FockCoupling.walsh h i else 0 else 0 := by sorry

def weave (p w : ℕ) := latch (p+w) ++ block p w ++ dagger (latch (p+w))

theorem weave_entry (i h : Fin (2^p)) (j r : Fin (2^w)) (s t o v : Bool) :
    run (weave p w) (ket (cell (payload i j) s o false)) (cell (payload h r) t v false) =
      if v = o then if o then
        run (base p w true) (ket (code (char s i j))) (code (char t h r))
      else if t = s ∧ h = i ∧ r = j then 1 else 0 else 0 := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Pulse Slot Masked Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      else if t = s ∧ h = i ∧ r = j then 1 else 0 else 0 := by sorry

def localGate (p w : ℕ) (a : Bool) : Circuit (p+w+3) :=
  if a then weave p w else toggle (p+w)

def mark (x : CharAt p w) (o : Bool) : Bits (p+w+3) :=
  field (field (code x ∘ low p w) o) false

theorem mark_char (i : Fin (2^p)) (j : Fin (2^w)) (s o : Bool) :
    mark (char s i j) o = cell (payload i j) s o false := by sorry

theorem char_eq (i h : Fin (2^p)) (j r : Fin (2^w)) (s t : Bool) :
    char t h r = char s i j ↔ t = s ∧ h = i ∧ r = j := by sorry

theorem local_entry (x y : CharAt p w) (a o v : Bool) :
    run (localGate p w a) (ket (mark x o)) (mark y v) =
      if v = o then if o then run (base p w a) (ket (code x)) (code y)
        else ket (code x) (code y) else 0 := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Pulse Slot Masked Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Uniform parameters (fun i => N i+3) (fun i => latch (N i)) := by sorry

theorem toggle_uniform (hn : Fast N) :
    Uniform parameters (fun i => N i+3) (fun i => toggle (N i)) := by sorry

theorem block_uniform (hp : Fast P) (hw : Fast W) :
    Uniform parameters (fun i => P i+W i+3) (fun i => block (P i) (W i)) := by sorry

theorem weave_uniform (hp : Fast P) (hw : Fast W) :
    Uniform parameters (fun i => P i+W i+3) (fun i => weave (P i) (W i)) := by sorry

theorem local_uniform (hp : Fast P) (hw : Fast W) (ha : Fast A) :
    Uniform parameters (fun i => P i+W i+3) (fun i => localGate (P i) (W i) (A i)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Pulse Slot Masked Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem count (p w : ℕ) (a : Bool) : (localGate p w a).length = cost p a := by sorry

def line (K p w : ℕ) (a : Bool) := bank (fun _ : Fin K => localGate p w a)

theorem line_cost (K p w : ℕ) (a : Bool) : (line K p w a).length = K*cost p a := by sorry

theorem line_uniform (hn : ∀ i, 0 < N i) (hN : Fast N) (hp : Fast P) (hw : Fast W)
    (ha : Fast A) :
    Uniform parameters (fun i => N i*(P i+W i+3)) (fun i => line (N i) (P i) (W i) (A i)) := by sorry

def enable (K p w : ℕ) (a e : Bool) : Circuit (K*(p+w+3)) := if e then line K p w a else []

theorem enable_uniform (hn : ∀ i, 0 < N i) (hN : Fast N) (hp : Fast P) (hw : Fast W)
    (ha : Fast A) (he : Fast E) :
    Uniform parameters (fun i => N i*(P i+W i+3))
      (fun i => enable (N i) (P i) (W i) (A i) (E i)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Pulse Slot Masked Compare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      mark (x.2 i) (x.1 i) := by sorry

theorem compare_line (x y : Initial p w K) (a : Bool)
    {C : Circuit (width (Initial p w K))}
    (hc : gated K (2*(2^p*2^w)) (base p w a) C) :
    run (line K p w a) (ket (strip x)) (strip y) = run C (ket (code x)) (code y) := by sorry

theorem mark_eq (x y : CharAt p w) (o v : Bool) :
    mark x o = mark y v ↔ o = v ∧ x = y := by sorry

theorem strip_inj : Function.Injective (strip (K:=K) (p:=p) (w:=w)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Pulse Slot Masked Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ∃ C, realizes K p w a e C := by sorry

def duo (K p w : ℕ) (a r : Bool) :=
  both (enable K p w a (!r)) (enable K p w a r)

def together (x : Pair p w K) := join (strip x.1) (strip x.2)

theorem duo_entry (a r : Bool) (x y : Pair p w K) {C D : Circuit (width (Initial p w K))}
    (hc : realizes K p w a (!r) C) (hd : realizes K p w a r D) :
    run (duo K p w a r) (ket (together x)) (together y) =
    run (both C D) (ket (code x)) (code y) := by sorry

theorem duo_cost (K p w : ℕ) (a r : Bool) : (duo K p w a r).length = K*cost p a := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Pulse Slot Masked Slot
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (left K K i) = lane x.1 i := by sorry

theorem source_right (x : Pair p w K) (i : Fin K) :
    GridTensorCore.read (OriginalAlphabet.Hot.rows (K+K) (p+w+2)) (words x)
      (right K K i) = lane x.2 i := by sorry

def cut (K n : ℕ) : Fin (K*n+K*n) ≃ Fin ((K+K)*n) :=
  finCongr (Nat.add_mul K K n).symm

theorem first_site (i : Fin K) (j : Fin n) :
    cut K n (left _ (K*n) (OriginalAlphabet.Hot.rows K n ⟨i,j⟩)) =
      OriginalAlphabet.Hot.rows (K+K) n ⟨left K K i,j⟩ := by sorry

theorem second_site (i : Fin K) (j : Fin n) :
    cut K n (right (K*n) _ (OriginalAlphabet.Hot.rows K n ⟨i,j⟩)) =
      OriginalAlphabet.Hot.rows (K+K) n ⟨right K K i,j⟩ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end
