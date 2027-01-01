import Reference.CollectiveSwaps.One
import Reference.ExteriorPowers.ExteriorTintClock
import Reference.ExteriorPowers.ExteriorJoinJoint
import Reference.Interactions.CollectiveSimulation
import Reference.CollectiveSwaps.RatioLarge
import Reference.ExteriorPowers.ExteriorTintPlace

-- Exterior Join Vac All
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One row bank for all requests, including the exact one-letter boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
open NandCompiler (ket join zeros)
open SchurControl (carry)
open SmallCycleControl (tagged)
open BitCircuit (code)
open ExteriorDual (rowScale rowSign)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {w r q n m k t N : ℕ} {F G H : ℕ → ℕ}
open Fisher (permute)
open Coset (amp)
open TMAdjoint (uniform_append uniform_dagger)
open SmallValid (bits)
open ExteriorDual (filled filled_middle filledRows)
open EffectiveLibraryBinary (nat_lt nat_eq nat_add nat_sub nat_mul)
open ExteriorDual (rowSign_norm orderAmplitude Orders)
open PulseSlot.Variable.Physical.Vacua (merged repeat_bound bank_input)
open PulseSlot.Variable.Physical.Vacua.Print (assemble action generated count)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.ClockLift.Stripe (merge)
open PulseRoutePlace (transport)
open GridTensorCore (state state_at)

def MakesBatch (s r q a : ℕ) (V : Circuit (s*nrow r+s*a)) :=
  ‖run V (ket (zeros (s*nrow r+s*a))) - clean (s*nrow r) (s*a) (rowBatch s r)‖ ≤
    s*(1/(q:ℝ))

theorem derive_batch (s r q a : ℕ) (V : Circuit (nrow r+a)) (he : MakesRow r q a V) :
    MakesBatch s r q a (assemble s (nrow r) a V) := by sorry

def allRows (s w q : ℕ) :=
  assemble s (nrow (2^w)) (spare w q) (rowAny w q)

theorem all_error (s w : ℕ) (hq : 0<q) :
    MakesBatch s (2^w) q (spare w q) (allRows s w q) := by sorry

theorem all_bound (s w q : ℕ) :
    s*nrow (2^w)+s*spare w q+(allRows s w q).length ≤ s*(40500100*2^w*profile w q) := by sorry

theorem all_print (hf : A2TM.Small F) (hg : Fast G) (hh : Fast H) (hs : ∀ i, 0<H i) :
    let W := fun i => H i * nrow (2^F i) + H i * spare (F i) (G i)
    let C := fun i => allRows (H i) (F i) (G i)
    Fast W ∧ Uniform parameters W C ∧ Uniform parameters W (fun i => dagger (C i)) := by sorry

theorem width_small (hf : Fast (fun z => 2^F z)) : A2TM.Small F := by sorry

end FourierSchur.ExteriorJoin
end

/-! The physical row bank carries precisely the vacuum vector of Appendix I. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
open NandCompiler (ket join zeros)
open SchurControl (carry)
open SmallCycleControl (tagged)
open BitCircuit (code)
open ExteriorDual (rowScale rowSign)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {w r q n m k t N : ℕ} {F G H : ℕ → ℕ}
open Fisher (permute)
open Coset (amp)
open TMAdjoint (uniform_append uniform_dagger)
open SmallValid (bits)
open ExteriorDual (filled filled_middle filledRows)
open EffectiveLibraryBinary (nat_lt nat_eq nat_add nat_sub nat_mul)
open ExteriorDual (rowSign_norm orderAmplitude Orders)
open PulseSlot.Variable.Physical.Vacua (merged repeat_bound bank_input)
open PulseSlot.Variable.Physical.Vacua.Print (assemble action generated count)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.ClockLift.Stripe (merge)
open PulseRoutePlace (transport)
open GridTensorCore (state state_at)
open ExteriorPulse (Copy Config Order fill vacuum weight sgn)
open GridTensorCore (read)
open Fock (Vec basis)
variable {s g : ℕ} {Γ : Type}

def wireCode (e : Fin s ≃ Copy Γ r) (x : Config Γ r) : Bits (s*nrow r) :=
  (read (rows s (nrow r))).symm (fun i =>
    code (digitInput (fun j => finSumFinEquiv (x (e i,j)))))

theorem wireCode_inj (e : Fin s ≃ Copy Γ r) : Function.Injective (wireCode e) := by sorry

def send (e : Fin s ≃ Copy Γ r) :
    Vec (ExteriorPulse.Register Unit Γ r) →ₗ[ℂ] Space (s*nrow r) :=
  Finsupp.linearCombination ℂ (fun x => ket (wireCode e x.2))

variable [Fintype Γ] [DecidableEq Γ]

def orderIndex (e : Fin s ≃ Copy Γ r) : Order Γ r ≃ (Fin s → PermRow r) :=
  Equiv.arrowCongr e.symm (Equiv.refl _)

theorem order_weight (e : Fin s ≃ Copy Γ r) (σ : Order Γ r) :
    weight σ = ∏ i, rowScale r * rowSign (orderIndex e σ i) := by sorry

theorem vacuum_wires (e : Fin s ≃ Copy Γ r) :
    send e (vacuum Γ r ()) = rowBatch s r := by sorry

end FourierSchur.ExteriorJoin
end

/-! Agreement with the two concrete banks of the four-phase implementation. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
open NandCompiler (ket join zeros)
open SchurControl (carry)
open SmallCycleControl (tagged)
open BitCircuit (code)
open ExteriorDual (rowScale rowSign)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {w r q n m k t N : ℕ} {F G H : ℕ → ℕ}
open Fisher (permute)
open Coset (amp)
open TMAdjoint (uniform_append uniform_dagger)
open SmallValid (bits)
open ExteriorDual (filled filled_middle filledRows)
open EffectiveLibraryBinary (nat_lt nat_eq nat_add nat_sub nat_mul)
open ExteriorDual (rowSign_norm orderAmplitude Orders)
open PulseSlot.Variable.Physical.Vacua (merged repeat_bound bank_input)
open PulseSlot.Variable.Physical.Vacua.Print (assemble action generated count)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.ClockLift.Stripe (merge)
open PulseRoutePlace (transport)
open GridTensorCore (state state_at)
open ExteriorPulse (Copy Config Order fill vacuum weight sgn)
open GridTensorCore (read)
open Fock (Vec basis)
variable {s g : ℕ} {Γ : Type}
open ExteriorTint.Masked (extra tray extent address localBits trayBits tray_read bothBanks group_at)
open ExteriorHaar (Register)
variable {p : ℕ}

def bankSide (g : ℕ) : (Fin g ⊕ Fin g) ≃ (Bool × Fin g) where
  toFun := Sum.elim (fun i => (false,i)) (fun i => (true,i))
  invFun x := if x.1 then Sum.inr x.2 else Sum.inl x.2
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro ⟨_|_,i⟩ <;> rfl

abbrev lines (g r : ℕ) := (g+g)*r

def coordinate (g r : ℕ) : Fin (lines g r) ≃ Copy (Bool × Fin g) r :=
  finProdFinEquiv.symm.trans
    ((finSumFinEquiv.symm.trans (bankSide g)).prodCongr (Equiv.refl _))

theorem bank_size (g w : ℕ) :
    lines g (2^w)*nrow (2^w) = extra g w := by sorry

theorem wire_at (e : Fin s ≃ Copy Γ r) (x : Config Γ r)
    (a : Fin s) (j : Fin r) (k : Fin (bits (r+r))) :
    wireCode e x (finProdFinEquiv (a,finProdFinEquiv (j,k))) =
      code (finSumFinEquiv (x (e a,j))) k := by sorry

abbrev trayIndex (γ : Fin g) (i j : Fin (2^w)) (k : Fin (bits (2^w+2^w))) :=
  finProdFinEquiv (γ,address w (finProdFinEquiv (finProdFinEquiv (i,j),k)))

theorem tray_at (x : Register g (2^w)) (q : Bool) (γ : Fin g)
    (i j : Fin (2^w)) (k : Fin (bits (2^w+2^w))) :
    trayBits x q (trayIndex γ i j k) =
      code (finSumFinEquiv (x.2 (((q,γ),i),j))) k := by sorry

abbrev rowIndex (y : Fin (g+g)) (i j : Fin (2^w)) (k : Fin (bits (2^w+2^w))) :=
  finProdFinEquiv (finProdFinEquiv (y,i),finProdFinEquiv (j,k))

theorem left_wire (γ : Fin g) (i j : Fin (2^w)) (k : Fin (bits (2^w+2^w))) :
    Fin.cast (bank_size g w) (rowIndex (finSumFinEquiv (Sum.inl γ)) i j k) =
      NandCompiler.left (tray g w) (tray g w) (trayIndex γ i j k) := by sorry

theorem right_wire (γ : Fin g) (i j : Fin (2^w)) (k : Fin (bits (2^w+2^w))) :
    Fin.cast (bank_size g w) (rowIndex (finSumFinEquiv (Sum.inr γ)) i j k) =
      NandCompiler.right (tray g w) (tray g w) (trayIndex γ i j k) := by sorry

theorem match_banks (x : Register g (2^w)) (a : Fin (lines g (2^w)*nrow (2^w))) :
    wireCode (coordinate g (2^w)) x.2 a = bothBanks x (Fin.cast (bank_size g w) a) := by sorry

def encoded (g w : ℕ) : Space (extra g w) :=
  ∑ x : Register g (2^w), vacuum (Bool × Fin g) (2^w) () x • ket (bothBanks x)

theorem vacuum_banks (h : lines g (2^w)*nrow (2^w) ≤ N) (j : extra g w ≤ N) :
    ReachPad h (rowBatch (lines g (2^w)) (2^w)) = ReachPad j (encoded g w) := by sorry

end FourierSchur.ExteriorJoin
end

/-! Complete two-bank preparation, including the all-zero auxiliary register and the reverse bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
open NandCompiler (ket join zeros)
open SchurControl (carry)
open SmallCycleControl (tagged)
open BitCircuit (code)
open ExteriorDual (rowScale rowSign)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {w r q n m k t N : ℕ} {F G H : ℕ → ℕ}
open Fisher (permute)
open Coset (amp)
open TMAdjoint (uniform_append uniform_dagger)
open SmallValid (bits)
open ExteriorDual (filled filled_middle filledRows)
open EffectiveLibraryBinary (nat_lt nat_eq nat_add nat_sub nat_mul)
open ExteriorDual (rowSign_norm orderAmplitude Orders)
open PulseSlot.Variable.Physical.Vacua (merged repeat_bound bank_input)
open PulseSlot.Variable.Physical.Vacua.Print (assemble action generated count)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.ClockLift.Stripe (merge)
open PulseRoutePlace (transport)
open GridTensorCore (state state_at)
open ExteriorPulse (Copy Config Order fill vacuum weight sgn)
open GridTensorCore (read)
open Fock (Vec basis)
variable {s g : ℕ} {Γ : Type}
open ExteriorTint.Masked (extra tray extent address localBits trayBits tray_read bothBanks group_at)
open ExteriorHaar (Register)
variable {p : ℕ}

abbrev issuedWidth (g w q : ℕ) :=
  lines g (2^w)*nrow (2^w)+lines g (2^w)*spare w q

def start (g w q : ℕ) : Circuit (issuedWidth g w q) :=
  allRows (lines g (2^w)) w q

theorem start_fit (g w q : ℕ) : extra g w ≤ issuedWidth g w q := by sorry

theorem start_error (g w : ℕ) (hq : 0<q) :
    let C := start g w q
    let x := ket (zeros (issuedWidth g w q))
    let y := ReachPad (start_fit g w q) (encoded g w)
    let δ := (lines g (2^w):ℝ)*(1/(q:ℝ))
    ‖run C x - y‖ ≤ δ ∧ ‖run (dagger C) y - x‖ ≤ δ := by sorry

theorem start_fee (g w q : ℕ) :
    issuedWidth g w q + (start g w q).length ≤
      81000200*g*(2^w)^2*profile w q := by sorry

theorem start_uniform (hg : Fast H) (hf : Fast (fun z => 2^F z)) (hq : Fast G)
    (hs : ∀ z, 0<H z) :
    let W := fun z => issuedWidth (H z) (F z) (G z)
    let C := fun z => start (H z) (F z) (G z)
    Fast W ∧ Uniform parameters W C ∧ Uniform parameters W (fun z => dagger (C z)) := by sorry

end FourierSchur.ExteriorJoin
end

/-! Load the two auxiliary banks next to arbitrary masked data words. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
open NandCompiler (ket join zeros)
open SchurControl (carry)
open SmallCycleControl (tagged)
open BitCircuit (code)
open ExteriorDual (rowScale rowSign)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {w r q n m k t N : ℕ} {F G H : ℕ → ℕ}
open Fisher (permute)
open Coset (amp)
open TMAdjoint (uniform_append uniform_dagger)
open SmallValid (bits)
open ExteriorDual (filled filled_middle filledRows)
open EffectiveLibraryBinary (nat_lt nat_eq nat_add nat_sub nat_mul)
open ExteriorDual (rowSign_norm orderAmplitude Orders)
open PulseSlot.Variable.Physical.Vacua (merged repeat_bound bank_input)
open PulseSlot.Variable.Physical.Vacua.Print (assemble action generated count)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.ClockLift.Stripe (merge)
open PulseRoutePlace (transport)
open GridTensorCore (state state_at)
open ExteriorPulse (Copy Config Order fill vacuum weight sgn)
open GridTensorCore (read)
open Fock (Vec basis)
variable {s g : ℕ} {Γ : Type}
open ExteriorTint.Masked (extra tray extent address localBits trayBits tray_read bothBanks group_at)
open ExteriorHaar (Register)
variable {p : ℕ}
open PulseSlot.Variable (Frame registerPair)
open PulseSlot.Variable.Physical.Masked (loaded)
open ExteriorTint.Masked (shell room register_norm)
open ExteriorHaar (initial)
open HaarLoops (States)
open Control (flat)
open ShuffleLift (slot)
open GridFlagAux (turn)
variable {K l a : ℕ}

def beside (x : Space n) (y : Space m) : Space (n+m) := ∑ i, x i • tagged i y

theorem beside_clean (x : Space n) (m : ℕ) :
    beside x (ket (zeros m)) = clean n m x := by sorry

theorem beside_word (x : Space n) (b : Bits m) :
    beside x (ket b) = slot (flat n m) b x := by sorry

theorem beside_pad (h : m≤N) (x : Space n) (y : Space m) :
    ReachPad (Nat.add_le_add_left h n) (beside x y) = beside x (ReachPad h y) := by sorry

theorem beside_distance (x : Space n) (y z : Space m) :
    ‖beside x y - beside x z‖ = ‖x‖ * ‖y-z‖ := by sorry

theorem beside_run (x : Space n) (C : Circuit m) :
    run (carry n C) (clean n m x) = beside x (run C (ket (zeros m))) := by sorry

theorem beside_error (x : Space n) (C : Circuit N) (h : m≤N) (y : Space m) :
    ‖run (carry n C) (clean n N x) - ReachPad (Nat.add_le_add_left h n) (beside x y)‖ =
      ‖x‖ * ‖run C (ket (zeros N)) - ReachPad h y‖ := by sorry

theorem beside_sum {I : Type} [Fintype I] (x : Space n) (u : I → Bits m) (f : I → ℂ) :
    beside x (∑ i, f i • ket (u i)) =
      ∑ i, slot (flat n m) (u i) (f i • x) := by sorry

abbrev data (K p w : ℕ) := (K+K)*(p+w+2)+(K+K)*1

theorem shell_vacuum (c : Frame p w K k) (f : Frame p w K l)
    (x : States k l (2^p) (2^w)) :
    shell c f (initial x) = beside (loaded K p w (registerPair c f x)) (encoded (2^p) w) := by sorry

def docked (K p w q : ℕ) := carry (data K p w) (start (2^p) w q)

theorem docked_error (c : Frame p w K k) (f : Frame p w K l)
    (x : States k l (2^p) (2^w)) (hq : 0<q) :
    let source := clean (data K p w) (issuedWidth (2^p) w q)
      (loaded K p w (registerPair c f x))
    let target := ReachPad (Nat.add_le_add_left (start_fit (2^p) w q) (data K p w))
      (shell c f (initial x))
    let δ := ‖x‖ * ((lines (2^p) (2^w):ℝ)*(1/(q:ℝ)))
    let C := docked K p w q
    ‖run C source - target‖ ≤ δ ∧ ‖run (dagger C) target - source‖ ≤ δ := by sorry

theorem docked_fee (K p w q : ℕ) :
    (docked K p w q).length ≤ 81000200*2^p*(2^w)^2*profile w q := by sorry

variable {A P : ℕ → ℕ}

theorem docked_print (hk : Fast A) (hp : Fast (fun z => 2^P z))
    (hw : Fast (fun z => 2^F z)) (hq : Fast G) :
    let W := fun z => data (A z) (P z) (F z) + issuedWidth (2^P z) (F z) (G z)
    let C := fun z => docked (A z) (P z) (F z) (G z)
    Fast W ∧ Uniform parameters W C ∧ Uniform parameters W (fun z => dagger (C z)) := by sorry

end FourierSchur.ExteriorJoin
end

/-! Full one-group circuits for a supplied swap library and the unconditional 7.1 library. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState nativeWidth native_norm)
open ElementaryFixed (W quant)
open BitCircuit (code)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n r p k l j b K N M : ℕ}

open OriginalAlphabet (padJoint pairWords padJoint_read padJoint_out)
open ExteriorMask (ctrl mask double)
open ExteriorDual (attach supported dataWidth pulse unstar woven)
open PulseSlot.Variable.Physical.Query.Wire (dictionary dictionary_read)
open SmallCycleControl (tagged)
open OriginalAlphabet.RowMove (tagged_ket)
open ExteriorCompress (longSlice longWidth long_le)
open SmallUniform (digitInput widen widen_length widen_run widen_uniform carry_uniform)
open SmallValid (bits)
variable {D m : ℕ} {ε : ℝ}
open ExteriorMask (clock)
open PulseSlot.Variable.Physical.Digit.Unified (Generated)
open DigitalPulse.Edge.Guard (Trace)
open SmallUniform (nplus nprod)
variable {c T s e : ℕ} {A S Y B J M' R : ℕ → ℕ}

theorem bound_clock (hc : 32 ≤ c) (he : (b:ℝ) ≤ Real.exp (2*T)) (hk : k ≤ b^2) (m : ℕ) :
    tariff (c*T) k m (Real.exp (-(T:ℝ))) ≤ (m+1:ℝ)*Real.exp (-(T:ℝ)) := by sorry

def GroupError (c T b m k r N : ℕ) (dual : Bool) (U : Circuit N)
    (F : Circuit (area (c*T) k (b^2) r b N)) : Prop :=
  Trace U F m ∧ F.length ≤ fee (c*T) k (b^2) r b m + m*U.length ∧
  ∀ (D : ℕ), r ≤ D → D ≤ b → ∀ (f : ExteriorDual.Vector k r), supported f → dataWidth D f →
    ∀ (t : ℝ), |t| ≤ 1 →
    let x := issued (b^2) b N (quant (c*T) t) f
    let y := issued (b^2) b N (quant (c*T) t) (pulse k r dual t f)
    let δ := (m+1:ℝ)*Real.exp (-(T:ℝ))*‖f‖
    ‖run F x - y‖ ≤ δ ∧ ‖run (dagger F) y - x‖ ≤ δ

theorem group_error {U : Circuit N} (hc : 32 ≤ c) (he : (b:ℝ) ≤ Real.exp (2*T))
    (hr : 0<r) (hk : k ≤ b^2) (hl : r*r ≤ b^2) (h : r+r ≤ b) (hm : b=m*r)
    (hU : SwapAction U (c*T) (b^2) b (Real.exp (-(T:ℝ)))) (dual : Bool) :
    GroupError c T b m k r N dual U (full (c*T) m hr hk hl h dual U) := by sorry

def Built (c T b m k r : ℕ) (dual : Bool) (u v : Σ n, Circuit n) : Prop :=
  ∃ V : Circuit (area (c*T) k (b^2) r b u.1), v = ⟨_,V⟩ ∧
    GroupError c T b m k r u.1 dual u.2 V

theorem build_group {U : ℕ → Σ n, Circuit n} (hc : 32 ≤ c)
    (hS : Fast S) (hR : Fast R) (hB : Fast B) (hT : Fast J) (hM : Fast M')
    (he : ∀ z, (B z:ℝ) ≤ Real.exp (2*J z)) (hr : ∀ z, 0<R z)
    (hk : ∀ z, S z ≤ B z^2) (h : ∀ z, R z+R z ≤ B z) (hm : ∀ z, B z = M' z*R z)
    (hu : Generated U) (hv : ∀ z, SwapAction (U z).2 (c*J z) (B z^2) (B z) (Real.exp (-(J z:ℝ))))
    (dual : Bool) :
    ∃ V : ℕ → Σ n, Circuit n, Generated V ∧
      ∀ z, Built c (J z) (B z) (M' z) (S z) (R z) dual (U z) (V z) := by sorry

theorem with_native :
    ∃ (c s e : ℕ) (V : ℕ → ℕ → Σ n, Circuit n) (G R' : Polynomial ℕ), 32 ≤ c ∧ 1 ≤ s ∧
      ∀ S R B J M' : ℕ → ℕ, Fast S → Fast R → Fast B → Fast J → Fast M' →
      (∀ z, (B z:ℝ) ≤ Real.exp (2*J z)) → (∀ z, 0<J z) → (∀ z, 0<R z) →
      (∀ z, S z ≤ B z^2) → (∀ z, R z+R z ≤ B z) → (∀ z, B z = M' z*R z) →
      ∀ dual : Bool, ∃ F : ℕ → Σ n, Circuit n,
      Generated F ∧ Generated (fun z => V (B z) (J z)) ∧
      ∀ z, (V (B z) (J z)).1 ≤ B z^2*(s*J z)^e ∧
        ExteriorMask.Paid G R' s (B z) (J z) (V (B z) (J z)) ∧
        Built c (J z) (B z) (M' z) (S z) (R z) dual (V (B z) (J z)) (F z) := by sorry

theorem with_swap {p : ℝ} (hp : 2 ≤ p) (hyp : MainSwap.Hypothesis p) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ S R B J M' : ℕ → ℕ, Fast S → Fast R → Fast B → Fast J → Fast M' →
      (∀ z, (B z:ℝ) ≤ Real.exp (J z)) → (∀ z, 0<J z) → (∀ z, 0<R z) →
      (∀ z, S z ≤ B z^2) → (∀ z, R z+R z ≤ B z) → (∀ z, B z = M' z*R z) →
      ∀ dual : Bool, ∃ U V : ℕ → Σ n, Circuit n,
      Generated U ∧ Generated V ∧
      ∀ z, ((U z).2.length:ℝ) ≤ MainSwap.price p C d (B z) (J z) ∧
        Built 32 (J z) (B z) (M' z) (S z) (R z) dual (U z) (V z) := by sorry

end FourierSchur.ExteriorJoin
end

end

-- Exterior Join Vac Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two alternating banks, with constants covering both regime
boundaries. The width charge includes a single bank for all rows. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.ExteriorJoin

theorem accuracy_error (B a : ℝ) {j w L K : ℕ} (hL : 1 ≤ L) (hc : 2^j * 2^w ≤ K)
    (hk : (K:ℝ) ≤ Real.exp (a*L)) :
    (lines (2^j) (2^w):ℝ)*(1/(accuracy B a L:ℝ)) ≤ Real.exp (-B*L) := by sorry

theorem accuracy_fee {B a : ℝ} {j w L K : ℕ} (hL : 240 ≤ L) (hq : factor B a ≤ L)
    (hw : w ≤ L^2) (hc : 2^j*(2^w)^2 ≤ 2*K) :
    issuedWidth (2^j) w (accuracy B a L) + (docked K j w (accuracy B a L)).length ≤ K*L^16 := by sorry

end FourierSchur.ExteriorJoin

end
end

-- Exterior Join Vac Binary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary generation of the whole pair of alternating banks and
their adjoints at a linear-in-L precision. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
open EffectiveLibraryBinary (nat_lt)
open TMAdjoint (uniform_append uniform_dagger)
open PulseSlot.Variable.Physical.Vacua.Print (assemble action generated count)
open PulseSlot.Variable.Physical.Digit.Unified (select select_uniform select_fast)
variable {F G H P A L : ℕ → ℕ}

theorem signed_dyadic (hw : A2TM.Small F) (hq : Fast G) (hp : ∀ i, 0<F i) :
    Fast (fun i => signedWidth (F i) (2^G i)) ∧
      Uniform parameters (fun i => signedWidth (F i) (2^G i))
        (fun i => signedChoices (hp i) (2^G i)) := by sorry

theorem row_dyadic (hf : A2TM.Small F) (hg : Fast G) (hp : ∀ i, 0<F i) :
    Fast (fun z => rowWork (F z) (2^G z)) ∧
      Uniform parameters (fun z => rowRoom (F z) (2^G z)) (fun z => makeRow (hp z) (2^G z)) := by sorry

theorem spare_dyadic (hw : A2TM.Small F) (hq : Fast G) :
    Fast (fun z => spare (F z) (2^G z)) := by sorry

theorem any_dyadic (hw : A2TM.Small F) (hq : Fast G) :
    Uniform parameters (fun z => nrow (2^F z)+spare (F z) (2^G z))
      (fun z => rowAny (F z) (2^G z)) := by sorry

theorem all_dyadic (hf : A2TM.Small F) (hg : Fast G) (hh : Fast H) (hs : ∀ i, 0<H i) :
    let W := fun i => H i * nrow (2^F i) + H i * spare (F i) (2^G i)
    let C := fun i => allRows (H i) (F i) (2^G i)
    Fast W ∧ Uniform parameters W C ∧ Uniform parameters W (fun i => dagger (C i)) := by sorry

theorem start_dyadic (hg : Fast H) (hf : Fast (fun z => 2^F z)) (hq : Fast G)
    (hs : ∀ z, 0<H z) :
    let W := fun z => issuedWidth (H z) (F z) (2^G z)
    let C := fun z => start (H z) (F z) (2^G z)
    Fast W ∧ Uniform parameters W C ∧ Uniform parameters W (fun z => dagger (C z)) := by sorry

theorem docked_dyadic (hk : Fast A) (hp : Fast (fun z => 2^P z))
    (hw : Fast (fun z => 2^F z)) (hq : Fast G) :
    let W := fun z => data (A z) (P z) (F z) + issuedWidth (2^P z) (F z) (2^G z)
    let C := fun z => docked (A z) (P z) (F z) (2^G z)
    Fast W ∧ Uniform parameters W C ∧ Uniform parameters W (fun z => dagger (C z)) := by sorry

theorem docked_binary (B a : ℝ) (hk : Fast A) (hp : Fast (fun z => 2^P z))
    (hw : Fast (fun z => 2^F z)) (hl : Fast L) :
    let W := fun z => data (A z) (P z) (F z) + issuedWidth (2^P z) (F z) (accuracy B a (L z))
    let C := fun z => docked (A z) (P z) (F z) (accuracy B a (L z))
    Fast W ∧ Uniform parameters W C ∧ Uniform parameters W (fun z => dagger (C z)) := by sorry

end FourierSchur.ExteriorJoin

end
end
