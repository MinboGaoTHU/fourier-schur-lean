import FourierSchur.CollectiveSwaps.One
import FourierSchur.ExteriorPowers.ExteriorTintClock
import FourierSchur.ExteriorPowers.ExteriorJoinJoint
import FourierSchur.Interactions.CollectiveSimulation
import FourierSchur.CollectiveSwaps.RatioLarge
import FourierSchur.ExteriorPowers.ExteriorTintPlace

-- Exterior Join Vac All
section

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
    MakesBatch s r q a (assemble s (nrow r) a V) :=
  assemble_error (k:=nrow r) (m:=a) s V (rowVac r) (rowVac_norm r) he

def allRows (s w q : ℕ) :=
  assemble s (nrow (2^w)) (spare w q) (rowAny w q)

theorem all_error (s w : ℕ) (hq : 0<q) :
    MakesBatch s (2^w) q (spare w q) (allRows s w q) :=
  derive_batch s (2^w) q (spare w q) (rowAny w q) (any_error w hq)

theorem all_bound (s w q : ℕ) :
    s*nrow (2^w)+s*spare w q+(allRows s w q).length ≤ s*(40500100*2^w*profile w q) := by
  rw [allRows,count _ _ _ _ (rowPos _),← Nat.mul_add,← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (any_fee w q)

theorem all_print (hf : A2TM.Small F) (hg : Fast G) (hh : Fast H) (hs : ∀ i, 0<H i) :
    let W := fun i => H i * nrow (2^F i) + H i * spare (F i) (G i)
    let C := fun i => allRows (H i) (F i) (G i)
    Fast W ∧ Uniform parameters W C ∧ Uniform parameters W (fun i => dagger (C i)) := by
  intro W C
  have ha := spare_fast hf hg
  have hr := row_fast (A2TMSqrt.power hf)
  exact ⟨nplus (nprod hh hr) (nprod hh ha),
    generated hh hr ha hs (fun _ => rowPos _) (any_print hf hg)⟩

theorem width_small (hf : Fast (fun z => 2^F z)) : A2TM.Small F := by
  have h := small_index.comp hf
  have he : (fun z => bits (2^F z)) = F :=
    funext fun z => Nat.clog_pow 2 (F z) (by decide)
  change A2TM.Small (fun z => bits (2^F z)) at h
  exact he ▸ h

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

theorem wireCode_inj (e : Fin s ≃ Copy Γ r) : Function.Injective (wireCode e) := by
  intro x y h
  have hx := (read (rows s (nrow r))).symm.injective h
  funext a
  obtain ⟨i,j⟩ := a
  obtain ⟨u,rfl⟩ := e.surjective i
  have h1 := BitCircuit.Encoding.inj (show
    code (digitInput (fun j => finSumFinEquiv (x (e u,j)))) =
      code (digitInput (fun j => finSumFinEquiv (y (e u,j)))) from congrFun hx u)
  exact finSumFinEquiv.injective (congrArg (fun t => t.data j) h1)

def send (e : Fin s ≃ Copy Γ r) :
    Vec (ExteriorPulse.Register Unit Γ r) →ₗ[ℂ] Space (s*nrow r) :=
  Finsupp.linearCombination ℂ (fun x => ket (wireCode e x.2))

variable [Fintype Γ] [DecidableEq Γ]

def orderIndex (e : Fin s ≃ Copy Γ r) : Order Γ r ≃ (Fin s → PermRow r) :=
  Equiv.arrowCongr e.symm (Equiv.refl _)

theorem order_weight (e : Fin s ≃ Copy Γ r) (σ : Order Γ r) :
    weight σ = ∏ i, rowScale r * rowSign (orderIndex e σ i) := by
  have hpow : (Real.sqrt (Nat.factorial r:ℝ))^s = Real.sqrt ((Nat.factorial r:ℝ)^s) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [← pow_mul,mul_comm s,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  rw [weight,Fintype.card_congr (orderIndex e),← Equiv.prod_comp e,Finset.prod_mul_distrib]
  simp only [PermRow,Fintype.card_fun,Fintype.card_perm,Fintype.card_fin,Finset.prod_const,
    Finset.card_univ,rowScale,Nat.cast_pow,← hpow,Complex.ofReal_pow,inv_pow]
  rfl

theorem vacuum_wires (e : Fin s ≃ Copy Γ r) :
    send e (vacuum Γ r ()) = rowBatch s r := by
  rw [vacuum,map_sum]
  simp only [map_smul,send,basis,Finsupp.linearCombination_single,one_smul]
  apply PiLp.ext
  intro b
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  simp only [PiLp.smul_apply,smul_eq_mul,rowBatch,state_at,rowVac,WithLp.ofLp_sum,
    Finset.sum_apply,Fintype.prod_sum,Finset.prod_mul_distrib]
  rw [← Equiv.sum_comp (orderIndex e)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have he : ket (wireCode e (fill σ)) =
      state (rows s (nrow r)) (fun i => ket (rowPacked (orderIndex e σ i))) := by
    have h := ExteriorCompress.row_ket (wireCode e (fill σ))
    simp only [wireCode,Equiv.apply_symm_apply] at h
    exact h.symm
  rw [he,state_at,order_weight e,Finset.prod_mul_distrib]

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
    lines g (2^w)*nrow (2^w) = extra g w := by
  unfold lines nrow extra tray extent
  rw [rowDigits]
  ring

theorem wire_at (e : Fin s ≃ Copy Γ r) (x : Config Γ r)
    (a : Fin s) (j : Fin r) (k : Fin (bits (r+r))) :
    wireCode e x (finProdFinEquiv (a,finProdFinEquiv (j,k))) =
      code (finSumFinEquiv (x (e a,j))) k := by
  have h : read (rows s (nrow r)) (wireCode e x) a (finProdFinEquiv (j,k)) =
      code (finSumFinEquiv (x (e a,j))) k := by
    rw [wireCode,Equiv.apply_symm_apply]
    exact SchurCode.pack_bit (fun t => code (finSumFinEquiv (x (e a,t)))) j k
  exact h

abbrev trayIndex (γ : Fin g) (i j : Fin (2^w)) (k : Fin (bits (2^w+2^w))) :=
  finProdFinEquiv (γ,address w (finProdFinEquiv (finProdFinEquiv (i,j),k)))

theorem tray_at (x : Register g (2^w)) (q : Bool) (γ : Fin g)
    (i j : Fin (2^w)) (k : Fin (bits (2^w+2^w))) :
    trayBits x q (trayIndex γ i j k) =
      code (finSumFinEquiv (x.2 (((q,γ),i),j))) k := by
  have h := congrFun (tray_read x q γ) (address w (finProdFinEquiv (finProdFinEquiv (i,j),k)))
  unfold localBits at h
  rw [Function.comp_apply,Equiv.symm_apply_apply] at h
  exact h.trans ((ExteriorCompress.at_code _ _ _).trans
    (congrArg (fun y => code y k) (group_at x q γ i j)))

abbrev rowIndex (y : Fin (g+g)) (i j : Fin (2^w)) (k : Fin (bits (2^w+2^w))) :=
  finProdFinEquiv (finProdFinEquiv (y,i),finProdFinEquiv (j,k))

theorem left_wire (γ : Fin g) (i j : Fin (2^w)) (k : Fin (bits (2^w+2^w))) :
    Fin.cast (bank_size g w) (rowIndex (finSumFinEquiv (Sum.inl γ)) i j k) =
      NandCompiler.left (tray g w) (tray g w) (trayIndex γ i j k) := by
  apply Fin.ext
  change (k.val+bits (2^w+2^w)*j.val)+(2^w*bits (2^w+2^w))*(i.val+2^w*γ.val) =
    (k.val+bits (2^w+2^w)*(j.val+2^w*i.val)) + extent w*γ.val
  generalize k.val = u
  rw [rowDigits]
  unfold extent
  ring

theorem right_wire (γ : Fin g) (i j : Fin (2^w)) (k : Fin (bits (2^w+2^w))) :
    Fin.cast (bank_size g w) (rowIndex (finSumFinEquiv (Sum.inr γ)) i j k) =
      NandCompiler.right (tray g w) (tray g w) (trayIndex γ i j k) := by
  apply Fin.ext
  change (k.val+bits (2^w+2^w)*j.val)+(2^w*bits (2^w+2^w))*(i.val+2^w*(g+γ.val)) =
    tray g w + ((k.val+bits (2^w+2^w)*(j.val+2^w*i.val)) + extent w*γ.val)
  generalize k.val = u
  rw [rowDigits]
  unfold tray extent
  ring

theorem match_banks (x : Register g (2^w)) (a : Fin (lines g (2^w)*nrow (2^w))) :
    wireCode (coordinate g (2^w)) x.2 a = bothBanks x (Fin.cast (bank_size g w) a) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (finProdFinEquiv : Fin (lines g (2^w)) × Fin (nrow (2^w)) ≃ _).surjective a
  obtain ⟨⟨j,k⟩,rfl⟩ := (finProdFinEquiv :
    Fin (2^w) × Fin (bits (2^w+2^w)) ≃ _).surjective v
  obtain ⟨⟨y,i⟩,rfl⟩ := (finProdFinEquiv : Fin (g+g) × Fin (2^w) ≃ _).surjective u
  obtain ⟨y,rfl⟩ := (finSumFinEquiv : Fin g ⊕ Fin g ≃ _).surjective y
  cases y with
  | inl γ =>
    rw [wire_at,left_wire,bothBanks,NandCompiler.join_left,tray_at]
    simp only [coordinate,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.prodCongr_apply,Prod.map_apply]
    rfl
  | inr γ =>
    rw [wire_at,right_wire,bothBanks,NandCompiler.join_right,tray_at]
    simp only [coordinate,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.prodCongr_apply,Prod.map_apply]
    rfl

def encoded (g w : ℕ) : Space (extra g w) :=
  ∑ x : Register g (2^w), vacuum (Bool × Fin g) (2^w) () x • ket (bothBanks x)

theorem vacuum_banks (h : lines g (2^w)*nrow (2^w) ≤ N) (j : extra g w ≤ N) :
    ReachPad h (rowBatch (lines g (2^w)) (2^w)) = ReachPad j (encoded g w) := by
  rw [← vacuum_wires (coordinate g (2^w)),encoded]
  generalize vacuum (Bool × Fin g) (2^w) () = v
  have he : v = ∑ x, v x • basis x := by
    ext x
    simp [basis,smul_eq_mul]
  conv_lhs => rw [he]
  simp only [map_sum,map_smul,send,basis,Finsupp.linearCombination_single,one_smul]
  refine Finset.sum_congr rfl fun x _ => congrArg (fun z : Space N => v x • z) ?_
  exact ExteriorCompress.pad_same (bank_size g w) h j _ _ (match_banks x)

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

theorem start_fit (g w q : ℕ) : extra g w ≤ issuedWidth g w q :=
  (bank_size g w).symm.le.trans (Nat.le_add_right ..)

theorem start_error (g w : ℕ) (hq : 0<q) :
    let C := start g w q
    let x := ket (zeros (issuedWidth g w q))
    let y := ReachPad (start_fit g w q) (encoded g w)
    let δ := (lines g (2^w):ℝ)*(1/(q:ℝ))
    ‖run C x - y‖ ≤ δ ∧ ‖run (dagger C) y - x‖ ≤ δ := by
  intro C x y δ
  have h : ‖run C x - y‖ ≤ δ := by
    unfold y
    rw [← vacuum_banks (Nat.le_add_right _ (lines g (2^w)*spare w q)),ReachPad_add]
    exact all_error (lines g (2^w)) w hq
  rw [ExteriorDual.reverse_distance]
  exact ⟨h,h⟩

theorem start_fee (g w q : ℕ) :
    issuedWidth g w q + (start g w q).length ≤
      81000200*g*(2^w)^2*profile w q := by
  refine (all_bound (lines g (2^w)) w q).trans_eq ?_
  unfold lines
  ring

theorem start_uniform (hg : Fast H) (hf : Fast (fun z => 2^F z)) (hq : Fast G)
    (hs : ∀ z, 0<H z) :
    let W := fun z => issuedWidth (H z) (F z) (G z)
    let C := fun z => start (H z) (F z) (G z)
    Fast W ∧ Uniform parameters W C ∧ Uniform parameters W (fun z => dagger (C z)) :=
  all_print (width_small hf) hq (nprod (nplus hg hg) hf)
    (fun z => Nat.mul_pos (Nat.add_pos_left (hs z) _) (pow_pos (by decide) _))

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
    beside x (ket (zeros m)) = clean n m x := by
  conv_rhs => rw [← NandCompiler.expand x]
  simp only [beside,map_sum,map_smul,OriginalAlphabet.RowMove.tagged_ket,NandCompiler.clean_ket]

theorem beside_word (x : Space n) (b : Bits m) :
    beside x (ket b) = slot (flat n m) b x := by
  conv_rhs => rw [← NandCompiler.expand x]
  simp only [beside,map_sum,map_smul,OriginalAlphabet.RowMove.tagged_ket,ShuffleLift.slot_ket]
  rfl

theorem beside_pad (h : m≤N) (x : Space n) (y : Space m) :
    ReachPad (Nat.add_le_add_left h n) (beside x y) = beside x (ReachPad h y) := by
  rw [beside,beside,map_sum]
  simp only [map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun v : Space (n+N) => x i • v)
    (OriginalAlphabet.ClockLift.Stripe.pad h i y)

theorem beside_distance (x : Space n) (y z : Space m) :
    ‖beside x y - beside x z‖ = ‖x‖ * ‖y-z‖ := by
  have e : beside x y - beside x z =
      ∑ i, slot (turn (flat n m)) i (x i • (y-z)) := by
    simp only [beside,tagged,map_smul,map_sub,smul_sub,Finset.sum_sub_distrib]
  rw [e]
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [HodgeLift.norm_sq (turn (flat n m)) (fun i : Bits n => i) Function.injective_id
    (fun i => x i • (y-z)),mul_pow,PiLp.norm_sq_eq_of_L2 _ x]
  simp only [norm_smul,mul_pow,Finset.sum_mul]

theorem beside_run (x : Space n) (C : Circuit m) :
    run (carry n C) (clean n m x) = beside x (run C (ket (zeros m))) := by
  rw [← beside_clean,beside,beside]
  simp only [carry,tagged,map_sum,map_smul,ShuffleLift.slot_run]

theorem beside_error (x : Space n) (C : Circuit N) (h : m≤N) (y : Space m) :
    ‖run (carry n C) (clean n N x) - ReachPad (Nat.add_le_add_left h n) (beside x y)‖ =
      ‖x‖ * ‖run C (ket (zeros N)) - ReachPad h y‖ := by
  rw [beside_run,beside_pad,beside_distance]

theorem beside_sum {I : Type} [Fintype I] (x : Space n) (u : I → Bits m) (f : I → ℂ) :
    beside x (∑ i, f i • ket (u i)) =
      ∑ i, slot (flat n m) (u i) (f i • x) := by
  simp only [map_smul,← beside_word,beside,tagged,map_sum,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

abbrev data (K p w : ℕ) := (K+K)*(p+w+2)+(K+K)*1

theorem shell_vacuum (c : Frame p w K k) (f : Frame p w K l)
    (x : States k l (2^p) (2^w)) :
    shell c f (initial x) = beside (loaded K p w (registerPair c f x)) (encoded (2^p) w) := by
  rw [encoded,beside_sum,shell]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hv : initial x z = vacuum (Bool × Fin (2^p)) (2^w) () z • x := rfl
  rw [hv]
  simp only [registerPair,Submodule.coe_smul_of_tower,PiLp.smul_apply,smul_eq_mul,mul_smul,
    ← Finset.smul_sum,map_smul]

def docked (K p w q : ℕ) := carry (data K p w) (start (2^p) w q)

theorem docked_error (c : Frame p w K k) (f : Frame p w K l)
    (x : States k l (2^p) (2^w)) (hq : 0<q) :
    let source := clean (data K p w) (issuedWidth (2^p) w q)
      (loaded K p w (registerPair c f x))
    let target := ReachPad (Nat.add_le_add_left (start_fit (2^p) w q) (data K p w))
      (shell c f (initial x))
    let δ := ‖x‖ * ((lines (2^p) (2^w):ℝ)*(1/(q:ℝ)))
    let C := docked K p w q
    ‖run C source - target‖ ≤ δ ∧ ‖run (dagger C) target - source‖ ≤ δ := by
  intro source target δ C
  rw [ExteriorDual.reverse_distance]
  apply and_self_iff.mpr
  unfold target C docked source
  rw [shell_vacuum,beside_error _ _ (start_fit (2^p) w q),LinearIsometry.norm_map,register_norm]
  exact mul_le_mul_of_nonneg_left (start_error (2^p) w hq).1 (norm_nonneg _)

theorem docked_fee (K p w q : ℕ) :
    (docked K p w q).length ≤ 81000200*2^p*(2^w)^2*profile w q := by
  rw [docked,SchurControl.length]
  exact (Nat.le_add_left ..).trans (start_fee ..)

variable {A P : ℕ → ℕ}

theorem docked_print (hk : Fast A) (hp : Fast (fun z => 2^P z))
    (hw : Fast (fun z => 2^F z)) (hq : Fast G) :
    let W := fun z => data (A z) (P z) (F z) + issuedWidth (2^P z) (F z) (G z)
    let C := fun z => docked (A z) (P z) (F z) (G z)
    Fast W ∧ Uniform parameters W C ∧ Uniform parameters W (fun z => dagger (C z)) := by
  intro W C
  have hd : Fast (fun z => data (A z) (P z) (F z)) :=
    nplus (nprod (nplus hk hk)
      (nplus (nplus (width_small hp).binary (width_small hw).binary) (fast_const 2)))
        (nprod (nplus hk hk) (fast_const 1))
  obtain ⟨hv,hu,_⟩ := start_uniform hp hw hq (fun _ => pow_pos (by decide) _)
  have hc := carry_uniform hu hd
  exact ⟨nplus hd hv,hc,uniform_dagger hc⟩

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
    tariff (c*T) k m (Real.exp (-(T:ℝ))) ≤ (m+1:ℝ)*Real.exp (-(T:ℝ)) := by
  rw [tariff,add_mul,one_mul]
  exact add_le_add le_rfl (clock hc he hk)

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
    GroupError c T b m k r N dual U (full (c*T) m hr hk hl h dual U) := by
  refine ⟨full_trace _ _ _ _ _ _ _ _,full_fee _ _ _ _ _ _ _ _,?_⟩
  intro D hw hD f hf hd t ht x y δ
  have hg := (full_error hU hk hl h hr hw hD hm hf hd ht dual).trans
    (mul_le_mul_of_nonneg_right (bound_clock hc he hk m) (norm_nonneg _))
  rw [ExteriorDual.reverse_distance]
  exact ⟨hg,hg⟩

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
      ∀ z, Built c (J z) (B z) (M' z) (S z) (R z) dual (U z) (V z) := by
  have hl (z : ℕ) : R z*R z ≤ B z^2 := by
    rw [sq]
    exact Nat.mul_le_mul ((Nat.le_add_right ..).trans (h z))
      ((Nat.le_add_right ..).trans (h z))
  have hK : Fast (fun z => B z^2) := by
    simp only [sq]
    exact nprod hB hB
  let V := fun z => full (c*J z) (M' z) (hr z) (hk z) (hl z) (h z) dual (U z).2
  refine ⟨fun z => ⟨_,V z⟩,?_,fun z => ⟨V z,rfl,group_error hc (he z) (hr z)
    (hk z) (hl z) (h z) (hm z) (hv z) dual⟩⟩
  exact full_print (nprod (fast_const c) hT) hS hK hR hB hu.1 hM hr hk hl h hu.2.1 dual

theorem with_native :
    ∃ (c s e : ℕ) (V : ℕ → ℕ → Σ n, Circuit n) (G R' : Polynomial ℕ), 32 ≤ c ∧ 1 ≤ s ∧
      ∀ S R B J M' : ℕ → ℕ, Fast S → Fast R → Fast B → Fast J → Fast M' →
      (∀ z, (B z:ℝ) ≤ Real.exp (2*J z)) → (∀ z, 0<J z) → (∀ z, 0<R z) →
      (∀ z, S z ≤ B z^2) → (∀ z, R z+R z ≤ B z) → (∀ z, B z = M' z*R z) →
      ∀ dual : Bool, ∃ F : ℕ → Σ n, Circuit n,
      Generated F ∧ Generated (fun z => V (B z) (J z)) ∧
      ∀ z, (V (B z) (J z)).1 ≤ B z^2*(s*J z)^e ∧
        ExteriorMask.Paid G R' s (B z) (J z) (V (B z) (J z)) ∧
        Built c (J z) (B z) (M' z) (S z) (R z) dual (V (B z) (J z)) (F z) := by
  obtain ⟨c,s,e,V,G,R',hc,hs,hv,he⟩ := ExteriorMask.supply_paid
  refine ⟨c,s,e,V,G,R',hc,hs,?_⟩
  intro S R B J M hS hR hB hJ hM hb hj hr hk h hm dual
  have hv' := hv B J hB hJ
  have ht (z : ℕ) := he (B z) (J z) ((hr z).trans_le ((Nat.le_add_right ..).trans (h z)))
    (hj z) (hb z)
  obtain ⟨F,hf,ha⟩ := build_group hc hS hR hB hJ hM hb hr hk h hm hv'
    (fun z => (ht z).2.1) dual
  exact ⟨F,hf,hv',fun z => ⟨(ht z).1,(ht z).2.2,ha z⟩⟩

theorem with_swap {p : ℝ} (hp : 2 ≤ p) (hyp : MainSwap.Hypothesis p) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ S R B J M' : ℕ → ℕ, Fast S → Fast R → Fast B → Fast J → Fast M' →
      (∀ z, (B z:ℝ) ≤ Real.exp (J z)) → (∀ z, 0<J z) → (∀ z, 0<R z) →
      (∀ z, S z ≤ B z^2) → (∀ z, R z+R z ≤ B z) → (∀ z, B z = M' z*R z) →
      ∀ dual : Bool, ∃ U V : ℕ → Σ n, Circuit n,
      Generated U ∧ Generated V ∧
      ∀ z, ((U z).2.length:ℝ) ≤ MainSwap.price p C d (B z) (J z) ∧
        Built 32 (J z) (B z) (M' z) (S z) (R z) dual (U z) (V z) := by
  obtain ⟨C,d,hC,he⟩ := MainSwap.primitive hp hyp
  refine ⟨C,d,hC,?_⟩
  intro S R B J M hS hR hB hJ hM hb hj hr hk h hm dual
  have hb' (z : ℕ) : 2 ≤ B z := (Nat.add_le_add (hr z) (hr z)).trans (h z)
  obtain ⟨U,hw,hu,hi,ha⟩ := he B J hB hJ hb' hj (fun z => (hb z).trans (MainSwap.clock_bound _))
  have hv' : Generated (fun z => ⟨_,U z⟩) := ⟨hw,hu,hi⟩
  have hle (z : ℕ) : (B z:ℝ) ≤ Real.exp (2*J z) := (hb z).trans
    (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) (J z)]))
  obtain ⟨F,hf,ht⟩ := build_group (c:=32) le_rfl hS hR hB hJ hM hle hr hk h hm hv'
    (fun z => (ha z).2) dual
  exact ⟨fun z => ⟨_,U z⟩,F,hv',hf,fun z => ⟨(ha z).1,ht z⟩⟩

end FourierSchur.ExteriorJoin
end

end

-- Exterior Join Vac Budget
section

/-! The two alternating banks, with constants covering both regime
boundaries. The width charge includes a single bank for all rows. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.ExteriorJoin

theorem accuracy_error (B a : ℝ) {j w L K : ℕ} (hL : 1 ≤ L) (hc : 2^j * 2^w ≤ K)
    (hk : (K:ℝ) ≤ Real.exp (a*L)) :
    (lines (2^j) (2^w):ℝ)*(1/(accuracy B a L:ℝ)) ≤ Real.exp (-B*L) :=
  dyadic_error B a hL (by unfold lines;rw [Nat.add_mul,two_mul];exact Nat.add_le_add hc hc) hk

theorem accuracy_fee {B a : ℝ} {j w L K : ℕ} (hL : 240 ≤ L) (hq : factor B a ≤ L)
    (hw : w ≤ L^2) (hc : 2^j*(2^w)^2 ≤ 2*K) :
    issuedWidth (2^j) w (accuracy B a L) + (docked K j w (accuracy B a L)).length ≤ K*L^16 := by
  rw [docked,SchurControl.length]
  exact (start_fee _ _ _).trans (dyadic_bound hL hq hw hc)

end FourierSchur.ExteriorJoin

end
end

-- Exterior Join Vac Binary
section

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
        (fun i => signedChoices (hp i) (2^G i)) := by
  have hm := nplus (fisher_width hw hq) (sign_print hw).1
  have ha := widen_uniform (cosetReflect_print hw.binary (A2TMSqrt.power hw) hp) hm
    (fun _ => signedFirst _ _)
  have hb := widen_uniform (tape_print hw hq hp) hm (fun _ => signedTape _ _)
  have hc := widen_uniform (sign_print hw).2 hm (fun _ => signedStep _ _)
  have hd := widen_uniform (fisherSparse_print hw hp) hm (fun _ => signedLast _ _)
  exact ⟨hm,uniform_append (uniform_append (uniform_append ha hb) hc) hd⟩

theorem row_dyadic (hf : A2TM.Small F) (hg : Fast G) (hp : ∀ i, 0<F i) :
    Fast (fun z => rowWork (F z) (2^G z)) ∧
      Uniform parameters (fun z => rowRoom (F z) (2^G z)) (fun z => makeRow (hp z) (2^G z)) := by
  obtain ⟨ha,hu⟩ := signed_dyadic hf hg hp
  obtain ⟨hb,hv⟩ := set_print hf hp
  have hw : Fast (fun z => rowWork (F z) (2^G z)) := nplus ha hb
  have hr : Fast (fun z => rowRoom (F z) (2^G z)) :=
    nplus (row_fast (A2TMSqrt.power hf)) hw
  exact ⟨hw,uniform_append (widen_uniform hu hr (fun z => rowA _ _))
    (widen_uniform hv hr (fun z => rowB _ _))⟩

theorem spare_dyadic (hw : A2TM.Small F) (hq : Fast G) :
    Fast (fun z => spare (F z) (2^G z)) := by
  have he : (fun z => spare (F z) (2^G z)) =
      (fun z => if 0<F z then rowWork (max (F z) 1) (2^G z) else 0) := by
    funext z
    cases F z with
    | zero => rfl
    | succ w => rw [if_pos (Nat.succ_pos _),max_eq_left (Nat.succ_pos w)];rfl
  rw [he]
  exact A2TM.choose (nat_lt.comp ((fast_const 0).pair hw.binary))
    (row_dyadic (some_width hw) hq (fun z => (Nat.zero_lt_one.trans_le (le_max_right (F z) 1)))).1 (fast_const 0)

theorem any_dyadic (hw : A2TM.Small F) (hq : Fast G) :
    Uniform parameters (fun z => nrow (2^F z)+spare (F z) (2^G z))
      (fun z => rowAny (F z) (2^G z)) := by
  have hp : ∀ z, 0 < max (F z) 1 := fun z => (Nat.zero_lt_one.trans_le (le_max_right (F z) 1))
  have hf := some_width hw
  obtain ⟨ha,hc⟩ := row_dyadic hf hq hp
  have hu := nplus (row_fast (A2TMSqrt.power hf)) ha
  have h0 : Uniform parameters (fun _ => tiny) (fun _ => tinyRow) :=
    uniform_not (i:=fun _ => tinyIndex) (fast_const _) (fast_const _)
  let ok := fun d : ℕ → Σ n, Circuit n =>
    Uniform parameters (fun z => (d z).1) (fun z => (d z).2)
  let offered := fun z => select (decide (0<F z)) (makeRow (hp z) (2^G z)) tinyRow
  have h1 : ok offered := select_uniform (nat_lt.comp ((fast_const 0).pair hw.binary))
    hu (fast_const tiny) hc h0
  have he0 (w q : ℕ) (hw : 0<max w 1) :
      select (decide (0<w)) (makeRow hw q) tinyRow = ⟨_,rowAny w q⟩ := by
    cases w with
    | zero => rfl
    | succ w =>
      have e : max (w+1) 1 = w+1 := max_eq_left (Nat.succ_pos _)
      unfold select
      rw [if_pos (decide_eq_true (Nat.succ_pos _))]
      generalize max (w+1) 1 = t at hw e ⊢
      subst t
      rfl
  have he : offered = (fun z => ⟨_,rowAny (F z) (2^G z)⟩) := funext fun z => he0 _ _ (hp z)
  rw [he] at h1
  exact h1

theorem all_dyadic (hf : A2TM.Small F) (hg : Fast G) (hh : Fast H) (hs : ∀ i, 0<H i) :
    let W := fun i => H i * nrow (2^F i) + H i * spare (F i) (2^G i)
    let C := fun i => allRows (H i) (F i) (2^G i)
    Fast W ∧ Uniform parameters W C ∧ Uniform parameters W (fun i => dagger (C i)) := by
  intro W C
  have ha := spare_dyadic hf hg
  have hr := row_fast (A2TMSqrt.power hf)
  exact ⟨nplus (nprod hh hr) (nprod hh ha),
    generated hh hr ha hs (fun _ => rowPos _) (any_dyadic hf hg)⟩

theorem start_dyadic (hg : Fast H) (hf : Fast (fun z => 2^F z)) (hq : Fast G)
    (hs : ∀ z, 0<H z) :
    let W := fun z => issuedWidth (H z) (F z) (2^G z)
    let C := fun z => start (H z) (F z) (2^G z)
    Fast W ∧ Uniform parameters W C ∧ Uniform parameters W (fun z => dagger (C z)) :=
  all_dyadic (width_small hf) hq (nprod (nplus hg hg) hf)
    (fun z => Nat.mul_pos (Nat.add_pos_left (hs z) _) (pow_pos (by decide) _))

theorem docked_dyadic (hk : Fast A) (hp : Fast (fun z => 2^P z))
    (hw : Fast (fun z => 2^F z)) (hq : Fast G) :
    let W := fun z => data (A z) (P z) (F z) + issuedWidth (2^P z) (F z) (2^G z)
    let C := fun z => docked (A z) (P z) (F z) (2^G z)
    Fast W ∧ Uniform parameters W C ∧ Uniform parameters W (fun z => dagger (C z)) := by
  intro W C
  have hd : Fast (fun z => data (A z) (P z) (F z)) :=
    nplus (nprod (nplus hk hk)
      (nplus (nplus (width_small hp).binary (width_small hw).binary) (fast_const 2)))
        (nprod (nplus hk hk) (fast_const 1))
  obtain ⟨hv,hu,_⟩ := start_dyadic hp hw hq (fun _ => pow_pos (by decide) _)
  have hc := carry_uniform hu hd
  exact ⟨nplus hd hv,hc,uniform_dagger hc⟩

theorem docked_binary (B a : ℝ) (hk : Fast A) (hp : Fast (fun z => 2^P z))
    (hw : Fast (fun z => 2^F z)) (hl : Fast L) :
    let W := fun z => data (A z) (P z) (F z) + issuedWidth (2^P z) (F z) (accuracy B a (L z))
    let C := fun z => docked (A z) (P z) (F z) (accuracy B a (L z))
    Fast W ∧ Uniform parameters W C ∧ Uniform parameters W (fun z => dagger (C z)) :=
  docked_dyadic hk hp hw (nprod (fast_const (factor B a)) hl)

end FourierSchur.ExteriorJoin

end
end
