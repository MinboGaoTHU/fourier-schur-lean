import FourierSchur.ExteriorPowers.ExteriorFlowDockActive
import FourierSchur.ExteriorPowers.ExteriorFlowDenseMachine
import FourierSchur.ExteriorPowers.ExteriorJoinVacAll
import FourierSchur.PulseGeneration.EdgePhysical
import FourierSchur.PulseCircuits.PrepareRoutes
import FourierSchur.CollectiveSwaps.Outer
import FourierSchur.ExteriorPowers.ExteriorFlowFixed
import FourierSchur.AlphabetCircuits.ActiveKeysAmplitude
import FourierSchur.PulseCircuits.WireRows
import FourierSchur.ExteriorPowers.ExteriorTintOperationPrint
import FourierSchur.Recursion.MarketDescent

-- Exterior Flow Dock Code
section

/-! The exterior circuit with both the physical initialization and its
adjoint included. The wire count is independent of both time indices. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 1800
noncomputable section
namespace FourierSchur.ExteriorFlow.Dock
open Model (Circuit Space Bits Layout clean dagger)
open Control (flat place)
open NandCompiler (join zeros)
open ShuffleLift (slot slot_run)
open PulseSlot.Variable (Frame)
open PulseSlot.Variable.Physical.Prepare (branched effort sampledKey)
open ExteriorJoin (issuedWidth lines data start_fit docked docked_error)
open ExteriorTint.Local (relative coordinate)
open ExteriorTint.Masked (shell room)
open HaarLoops (States)
open OriginalAlphabet.RationalPair (library)
open OriginalAlphabet.PulseAddress.Bank.All
open Program.Machine (groups rank device precision wires compile Accurate)
open HaarFinalParam (bits)
open PaddedPhysical (countPower SetZero blockHamiltonian block_self)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {A C R B a : ℝ} {dual : Bool} {x K h q k l : ℕ}
    {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

def copies (B a : ℝ) (x : ℕ) := 2^((2*⌈B⌉₊+2*⌈a⌉₊+20)*L x)

def head (A C R B a : ℝ) (dual : Bool) (x : ℕ) :=
  width A C R B a dual x + (2*(32*precision B a x)+4)

def labels (a : ℝ) (x K : ℕ) :=
  effort (groups x K+rank x K) (library.length (L x) (d x) a)

def spare (N : ℕ → ℕ) (A C R B a : ℝ) (dual : Bool) (x K q : ℕ) :=
  issuedWidth (2^groups x K) (rank x K) q +
    (head A C R B a dual x + device N B a x K)

def W (N : ℕ → ℕ) (A C R B a : ℝ) (dual : Bool) (x K h q : ℕ) :=
  ExteriorJoin.data K (groups x K) (rank x K) + (h + spare N A C R B a dual x K q)

def coat (K j w h q s m : ℕ) (S : Circuit (s+room K j w+m+h)) :
    Circuit (span K j w h q s m) :=
  let P := stage K j w h q s m
  P ++ place (inside K j w h q s m) S ++ dagger P

def code (D : ∀ z, Circuit (N z)) (K h q : ℕ) (i : Fin (digits A C x))
    (u : Fin (outer R a dual x)) (Q : Circuit (width A C R B a dual x)) :
    Circuit (W N A C R B a dual x K h q) :=
  coat K (groups x K) (rank x K) h q (head A C R B a dual x) (device N B a x K)
    (compile (B:=B) D K h i u Q)

theorem split_bits (x K : ℕ) : bits (L x) countPower (d x) = groups x K+rank x K :=
  (Nat.sub_add_cancel (show rank x K ≤ bits (L x) countPower (d x) from min_le_left _ _)).symm

theorem coat_error {j w p t m : ℕ} {δ : ℝ}
    (hq : 0 < q) (dual : Bool) (T : Haar.Design (2^j*2^w))
    {tags : Fin T.n → Bits h} (htags : Function.Injective tags)
    (c : PulseSlot.Variable.Frame j w K k) (f : PulseSlot.Variable.Frame j w K l) (ψ y : States k l (2^j) (2^w))
    (hn : ‖y‖ = ‖ψ‖) (S : Circuit (t+(2*p+4)+room K j w+m+h))
    (hs : ‖Model.run S (signal p t m dual T tags c f ψ) - signal p t m dual T tags c f y‖ ≤ δ*‖ψ‖) :
    let s := t+(2*p+4)
    let X := entry q s m dual T tags c f ψ
    let Y := entry q s m dual T tags c f y
    let U := coat K j w h q s m S
    ‖Model.run U X-Y‖ ≤ (δ+2*loss j w q)*‖ψ‖ ∧
    ‖Model.run (dagger U) Y-X‖ ≤ (δ+2*loss j w q)*‖ψ‖ := by
  intro s X Y U
  rw [ExteriorDual.reverse_distance,and_self]
  let P := stage K j w h q s m
  let E := inside K j w h q s m
  let J := fun v => slot E (zeros _) (signal p t m dual T tags c f v)
  have h₁ : ‖Model.run P X-J ψ‖ ≤ loss j w q * ‖ψ‖ :=
    (stage_error hq t p m dual T htags c f ψ).2
  have h₂ : ‖Model.run P Y-J y‖ ≤ loss j w q * ‖ψ‖ :=
    (stage_error hq t p m dual T htags c f y).2.trans_eq (congrArg (loss j w q * ·) hn)
  have h₃ : ‖Model.run (place E S) (J ψ)-J y‖ ≤ δ*‖ψ‖ := by
    unfold J
    rw [slot_run,← map_sub,LinearIsometry.norm_map]
    exact hs
  change ‖Model.run (P ++ place E S ++ dagger P) X-Y‖ ≤ _
  rw [Model.run_append,Model.run_append,Model.run_dagger,← (Model.run P).norm_map,
    map_sub,LinearIsometryEquiv.apply_symm_apply]
  have h₄ : ‖Model.run (place E S) (Model.run P X)-Model.run (place E S) (J ψ)‖ ≤
      loss j w q * ‖ψ‖ := by
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact h₁
  rw [norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ (J y) _).trans
    ((add_le_add ((norm_sub_le_norm_sub_add_norm_sub _
      (Model.run (place E S) (J ψ)) _).trans (add_le_add h₄ h₃)) h₂).trans_eq (by ring))

end FourierSchur.ExteriorFlow.Dock

end
end

-- Exterior Flow Dock Error
section

/-! Both directions of the dense simulation, starting and ending on
the prepared frame and the retained design basis, all other bits zero. -/
set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 10800
set_option synthInstance.maxHeartbeats 395000
set_option synthInstance.maxSize 1900
noncomputable section
namespace FourierSchur.ExteriorFlow.Dock
open Model (Circuit dagger)
open NandCompiler (zeros)
open PulseSlot.Variable (Frame)
open PulseSlot.Variable.Physical.Prepare (branched sampledKey)
open ExteriorTint.Local (Sector)
open HaarLoops (States)
open OriginalAlphabet.RationalPair (library)
open OriginalAlphabet.PulseAddress.Bank.All
open Program.Machine (groups rank device precision wires compile Accurate domain fits)
open HaarFinalParam (bits)
open PaddedPhysical (countPower SetZero blockHamiltonian)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {A C R B a : ℝ} {dual : Bool} {x K k l : ℕ}
    {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

attribute [local irreducible] groups rank L d
theorem action_active (hL : 240 ≤ L x) (hd : 2^bits (L x) countPower (d x) ≤ K)
    (hk : (K:ℝ) ≤ Real.exp (a*L x))
    {i : Fin (digits A C x)} {u : Fin (outer R a dual x)}
    {Q : Circuit (width A C R B a dual x)}
    (hS : Accurate N K (labels a x K) B i u
      (compile (B:=B) D K (labels a x K) i u Q))
    (hc : k ≤ 2^groups x K * 2^rank x K * 2^rank x K)
    (hf : l ≤ 2^groups x K * 2^rank x K * 2^rank x K)
    (c : PulseSlot.Variable.Frame (groups x K) (rank x K) K k) (f : PulseSlot.Variable.Frame (groups x K) (rank x K) K l)
    (ψ : States k l (2^groups x K) (2^rank x K)) (hψ : SetZero ψ) :
    let q := copies B a x
    let X : States k l (2^groups x K) (2^rank x K) → Model.Space (W N A C R B a dual x K (labels a x K) q) := fun ξ => branched (split_bits x K) (domain x K) hL dual c f ξ a
      (zeros (spare N A C R B a dual x K q))
    let y := QueryPrecision.evolution (blockHamiltonian k l (2^groups x K*2^rank x K) dual)
      (2^groups x K*2^rank x K:ℕ) (angle i u) ψ
    let V := code (B:=B) D K (labels a x K) q i u Q
    ‖Model.run V (X ψ)-X y‖ ≤ 3*Real.exp (-B*L x)*‖ψ‖ ∧
    ‖Model.run (dagger V) (X y)-X ψ‖ ≤ 3*Real.exp (-B*L x)*‖ψ‖ := by
  intro q X y V
  let h := labels a x K
  let p := 32*precision B a x
  let t := width A C R B a dual x
  let m := device N B a x K
  let S := compile (B:=B) D K h i u Q
  let T := library.sampler (domain x K) hL a
  let tags := sampledKey (split_bits x K) (domain x K) hL a
  have ht : Function.Injective tags :=
    PulseSlot.Variable.Physical.Prepare.key_injective (split_bits x K) (domain x K) hL a
  let sec : Sector a x K h :=
    ⟨k,l,_,OriginalAlphabet.coefficient_lower a,T,library.sampler_good (domain x K) hL a,
      hc,hf,tags,ht,c,f⟩
  have hn : ‖y‖ = ‖ψ‖ := ContinuousLinearMap.norm_map_of_mem_unitary
    (QueryPrecision.evolution_unitary
      (show IsSelfAdjoint (blockHamiltonian k l (2^groups x K*2^rank x K) dual)
        from PaddedPhysical.block_self k l _ dual) (2^groups x K*2^rank x K:ℕ) (angle i u)) ψ
  have hs : ‖Model.run S (sec.embed N A C R B dual ψ)-sec.embed N A C R B dual y‖ ≤
      Real.exp (-B*L x)*‖sec.embed N A C R B dual ψ‖ := sec.run_error hS ψ hψ
  rw [LinearIsometry.norm_map] at hs
  have hq : 0 < q := ExteriorJoin.accuracy_pos B a (L x)
  have hprice : loss (groups x K) (rank x K) q ≤ Real.exp (-B*L x) :=
    ExteriorJoin.accuracy_error B a (show 0 < L x from by omega) ((domain x K).trans_le hd) hk
  have hfee := mul_le_mul_of_nonneg_right (show Real.exp (-B*L x) +
    2*loss (groups x K) (rank x K) q ≤ 3*Real.exp (-B*L x) by linarith only [hprice])
    (norm_nonneg ψ)
  obtain ⟨h₀,h₁⟩ := coat_error (h:=h) (p:=p) (t:=t) (m:=m) (δ:=Real.exp (-B*L x))
    hq dual T ht c f ψ y hn S hs
  have g := And.intro (h₀.trans hfee) (h₁.trans hfee)
  have pad (φ : States k l (2^groups x K) (2^rank x K)) :
      PulseSlot.Variable.padData c f φ = PulseSlot.Variable.registerPair c f φ := rfl
  dsimp +instances only [V,X,code,branched,PulseSlot.Variable.Physical.Prepare.before,spare,head,W,ExteriorJoin.data,
    PulseSlot.Variable.Physical.Masked.total,labels,PulseSlot.Variable.Physical.Prepare.effort,PulseSlot.Variable.Physical.Prepare.seed]
  simp only [pad]
  dsimp +instances only [span,entry,S,h,t,T,tags,m,p,ExteriorJoin.data,labels,
    PulseSlot.Variable.Physical.Prepare.effort,PulseSlot.Variable.Physical.Prepare.seed] at g
  with_reducible_and_instances exact g

theorem action (hL : 240 ≤ L x) (hd : 2^bits (L x) countPower (d x) ≤ K)
    (hk : (K:ℝ) ≤ Real.exp (a*L x))
    {i : Fin (digits A C x)} {u : Fin (outer R a dual x)}
    {Q : Circuit (width A C R B a dual x)}
    (hS : Accurate N K (labels a x K) B i u
      (compile (B:=B) D K (labels a x K) i u Q))
    (hc : k ≤ d x*d x) (hf : l ≤ d x*d x)
    (c : PulseSlot.Variable.Frame (groups x K) (rank x K) K k) (f : PulseSlot.Variable.Frame (groups x K) (rank x K) K l)
    (ψ : States k l (2^groups x K) (2^rank x K)) (hψ : SetZero ψ) :
    let q := copies B a x
    let X : States k l (2^groups x K) (2^rank x K) → Model.Space (W N A C R B a dual x K (labels a x K) q) := fun ξ => branched (split_bits x K) (domain x K) hL dual c f ξ a
      (zeros (spare N A C R B a dual x K q))
    let y := QueryPrecision.evolution (blockHamiltonian k l (2^groups x K*2^rank x K) dual)
      (2^groups x K*2^rank x K:ℕ) (angle i u) ψ
    let V := code (B:=B) D K (labels a x K) q i u Q
    ‖Model.run V (X ψ)-X y‖ ≤ 3*Real.exp (-B*L x)*‖ψ‖ ∧
    ‖Model.run (dagger V) (X y)-X ψ‖ ≤ 3*Real.exp (-B*L x)*‖ψ‖ :=
  action_active hL hd hk hS (fits c hc) (fits f hf) c f ψ hψ

end FourierSchur.ExteriorFlow.Dock

end
end

-- Exterior Flow Dock Ledger
section

/-! Vacuum preparation and its inverse cost only ordinary gates.
Both directions of the complete circuit retain the exact same swap
itinerary, including the clock precision at every invocation. -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.ExteriorFlow.Dock
open Model (Circuit Layout dagger dagger_cost)
open Control (place place_length)
open PulseSlot.Visit (dagger_embed)
open ExteriorTint.Local (reference_bill)
open ExteriorJoin (factor issuedWidth docked)
open OriginalAlphabet.PulseAddress.Bank.All
open Program.Machine (groups rank device precision wires compile Ledger domain fits)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
open QueryPhysical (Billed)
variable {A C R B a : ℝ} {dual : Bool} {x K h n m l e r : ℕ}
    {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

theorem sandwich_bill {lib : QueryPhysical.Library} {f : ℕ} {cs : List ℕ}
    (P : Circuit n) {S : Circuit n} (hs : Billed lib S f cs) :
    Billed lib (P ++ S ++ dagger P) (P.length+f+P.length) cs := by
  have hp := ((Billed.gates (lib:=lib) P).seq hs).seq (Billed.gates (dagger P))
  simpa only [dagger_cost,List.nil_append,List.append_nil] using hp

theorem sandwich (hL : 240 ≤ L x) {P S : Circuit n} (hp : P.length ≤ K*L x^r)
    (hs : Ledger D e K B a x S) :
    Ledger D (max e r+1) K B a x (P ++ S ++ dagger P) := by
  obtain ⟨hsq,hd,f,hf,hfw,hrv,hlen⟩ := hs
  have hu : K*L x^e ≤ K*L x^(max e r) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hv : K*L x^r ≤ K*L x^(max e r) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hw : 3 * (K*L x^(max e r)) ≤ K*L x^(max e r+1) := by
    calc
      _ ≤ L x * (K*L x^(max e r)) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  refine ⟨hsq.trans (by omega),hd,P.length+f+P.length,by omega,sandwich_bill P hfw,?_,?_⟩
  · have hdg (U V : Circuit n) : dagger (U++V) = dagger V ++ dagger U := by
      simp only [dagger,List.reverse_append,List.map_append]
    rw [hdg,hdg,TMAdjoint.involutive,← List.append_assoc]
    exact sandwich_bill P hrv
  · rw [List.length_append,List.length_append,dagger_cost,hlen]
    omega

theorem embed {S : Circuit n} (E : Layout m n l) (hs : Ledger D e K B a x S) :
    Ledger D e K B a x (place E S) := by
  obtain ⟨hsq,hd,f,hf,hfw,hrv,hlen⟩ := hs
  refine ⟨hsq,hd,f,hf,reference_bill E hfw,?_,(place_length E S).trans hlen⟩
  rw [dagger_embed]
  exact reference_bill E hrv

theorem vacuum_fee (hL : 240 ≤ L x) (hd : 2^bits (L x) countPower (d x) ≤ K)
    (hk : Nat.clog 2 K ≤ L x^2) (hq : factor B a ≤ L x) :
    issuedWidth (2^groups x K) (rank x K) (copies B a x) +
      (docked K (groups x K) (rank x K) (copies B a x)).length ≤ K*L x^16 := by
  have hw : rank x K ≤ L x^2 :=
    (min_le_right _ _).trans ((Nat.sub_le _ _).trans hk)
  refine ExteriorJoin.accuracy_fee hL hq hw ?_
  rw [sq,← Nat.mul_assoc,domain]
  exact Moments.dense_capacity hd

theorem ledger (hL : 240 ≤ L x) (hd : 2^bits (L x) countPower (d x) ≤ K)
    (hk : Nat.clog 2 K ≤ L x^2) (hq : factor B a ≤ L x)
    {i : Fin (digits A C x)} {u : Fin (outer R a dual x)}
    {Q : Circuit (width A C R B a dual x)}
    (hs : Ledger D e K B a x (compile (B:=B) D K h i u Q)) :
    Ledger D (max e 16+1) K B a x (code (B:=B) D K h (copies B a x) i u Q) := by
  dsimp only [code,coat]
  refine sandwich (r:=16) hL ?_ (embed _ hs)
  erw [stage,place_length]
  exact (Nat.le_add_left _ _).trans (vacuum_fee hL hd hk hq)

end FourierSchur.ExteriorFlow.Dock

end
end

-- Exterior Tint Dock Size
section

/-! Binary tape generation for the physical vacuum and timed operation.
The dyadic precision is supplied by its exponent, avoiding any need
to expand the reciprocal accuracy on the binary input tape. -/
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 2000
noncomputable section
namespace FourierSchur.ExteriorFlow.Dock
open Model (Circuit dagger)
open Model.Generation (Uniform)
open SmallEraseTM (parameters)
open A2TM EffectiveLibraryBits
open EffectiveLibraryBinary (nat_sub)
open OriginalAlphabet.PulseAddress (small_width small_group slope)
open OriginalAlphabet.PulseAddress.Bank.All
open OriginalAlphabet.GridPrinter (fadd fmul)
open OriginalAlphabet.GridPrinter.Request (parse_fast)
open OriginalAlphabet.Hot.Actual (fast_length pair_nat)
open OriginalAlphabet.WalkPrinter (power_fast)
open ExteriorJoin (data issuedWidth docked)
open Program.Machine (groups rank precision precisionFactor alphabet device key)
open PulseSlot.Variable.Physical.Masked (total_fast)
open PulseSlot.Variable.Physical.Prepare (effort_fast)
open PaddedPhysical (countPower)
open HaarFinalParam (degree)
open TMAdjoint (uniform_append uniform_dagger)
variable {A C R B a : ℝ} {dual : Bool} {N X G K H : ℕ → ℕ}

theorem round_fast (B a : ℝ) {Y : ℕ → ℕ} (hy : Small Y) :
    Fast (fun z => 2^((2*⌈B⌉₊+2*⌈a⌉₊+20)*Y z)) :=
  A2TMSqrt.power ((Small.const _).mul hy)

theorem copies_fast (B a : ℝ) (hl : Small (fun z => L (X z))) :
    Fast (fun z => copies B a (X z)) := round_fast B a hl

theorem digit_sizes (hx : Fast X) (hk : Fast K) :
    Small (fun z => groups (X z) (K z)) ∧ Small (fun z => rank (X z) (K z)) := by
  have h := small_width (L_fast.comp hx) (parse_fast.snd.snd.snd.fst.comp hx)
  have hr := small_group hk h
  exact ⟨h.sub hr,hr⟩

theorem labels_fast (a : ℝ) (hx : Fast X) (hk : Fast K) :
    Fast (fun z => labels a (X z) (K z)) := by
  obtain ⟨hj,hr⟩ := digit_sizes hx hk
  exact effort_fast (fadd hj.binary hr.binary)
    (fast_length a (L_fast.comp hx) (parse_fast.snd.snd.snd.fst.comp hx))

theorem head_fast (A C R B a : ℝ) (dual : Bool) (hx : Fast X) :
    Fast (fun z => head A C R B a dual (X z)) := by
  have hl := L_fast.comp hx
  have ht := fmul (fast_const (slope B a)) hl
  have hp := fmul (fast_const (precisionFactor B a)) hl
  exact fadd (fmul ((cells_fast A C R a dual).comp hx) (fadd ht (fast_const 2)))
    (fadd (fmul (fast_const 2) (fmul (fast_const 32) hp)) (fast_const 4))

theorem device_fast (B a : ℝ) (hn : Fast N) (hx : Fast X) (hk : Fast K) :
    Fast (fun z => device N B a (X z) (K z)) := by
  have hl := L_fast.comp hx
  obtain ⟨hj,hr⟩ := digit_sizes hx hk
  have hl' := power_fast hl (Small.const (degree countPower))
  have hy : Fast (fun z => alphabet (X z) (K z)) :=
    fmul (fmul (fast_const 2) (A2TMSqrt.power hr)) hl'
  have ht := fmul (fast_const (precisionFactor B a)) hl
  have hu := hn.comp (pair_nat hy ht)
  exact (ExteriorDual.Dense.program_print hk (A2TMSqrt.power hj) hj.binary hr.binary
    (A2TMSqrt.power hr) hy (fmul (fast_const 32) ht) hu (fast_const 1)
    (fun _ => Nat.two_pow_pos _) (fun _ => Nat.one_pos)
    (fun _ => ExteriorTint.Local.capacity_min _ (Nat.succ_pos _))
    (DigitalPulse.Edge.uniform_blank hu) false).1

def PrintedVacuum (X K G : ℕ → ℕ) :=
  let j := fun z => groups (X z) (K z)
  let w := fun z => rank (X z) (K z)
  let V := fun z => issuedWidth (2^j z) (w z) (G z)
  let D := fun z => ExteriorJoin.data (K z) (j z) (w z)
  Fast (fun z => D z + V z) ∧
    Uniform parameters (fun z => D z + V z) (fun z => docked (K z) (j z) (w z) (G z))

theorem PrintedVacuum.regular (hx : Fast X) (hk : Fast K) (hg : Fast G) :
    PrintedVacuum X K G := by
  obtain ⟨hj,hr⟩ := digit_sizes hx hk
  obtain ⟨hu,hv,_⟩ := ExteriorJoin.docked_print hk (A2TMSqrt.power hj) (A2TMSqrt.power hr) hg
  exact ⟨hu,hv⟩

theorem PrintedVacuum.binary (B a : ℝ) (hx : Fast X) (hk : Fast K) :
    PrintedVacuum X K (fun z => copies B a (X z)) := by
  obtain ⟨hj,hr⟩ := digit_sizes hx hk
  obtain ⟨hu,hv,_⟩ := ExteriorJoin.docked_binary B a hk
    (A2TMSqrt.power hj) (A2TMSqrt.power hr) (L_fast.comp hx)
  exact ⟨hu,hv⟩

theorem PrintedVacuum.issued (hv : PrintedVacuum X K G) (hx : Fast X) (hk : Fast K) :
    Fast (fun z => issuedWidth (2^groups (X z) (K z)) (rank (X z) (K z)) (G z)) := by
  obtain ⟨hj,hr⟩ := digit_sizes hx hk
  have hd : Fast (fun z => ExteriorJoin.data (K z) (groups (X z) (K z)) (rank (X z) (K z))) :=
    total_fast hk hj.binary hr.binary
  have hh := nat_sub.comp (hv.1.pair hd)
  simpa only [Nat.add_sub_cancel_left] using hh

theorem PrintedVacuum.spare (hv : PrintedVacuum X K G) (A C R B a : ℝ)
    (dual : Bool) (hn : Fast N) (hx : Fast X) (hk : Fast K) :
    Fast (fun z => spare N A C R B a dual (X z) (K z) (G z)) :=
  fadd (hv.issued hx hk) (fadd (head_fast A C R B a dual hx) (device_fast B a hn hx hk))

theorem spare_fast (A C R B a : ℝ) (dual : Bool) (hn : Fast N) (hx : Fast X)
    (hk : Fast K) (hg : Fast G) :
    Fast (fun z => spare N A C R B a dual (X z) (K z) (G z)) :=
  (PrintedVacuum.regular hx hk hg).spare A C R B a dual hn hx hk

theorem spare_binary (A C R B a : ℝ) (dual : Bool) (hn : Fast N) (hx : Fast X)
    (hk : Fast K) :
    Fast (fun z => spare N A C R B a dual (X z) (K z) (copies B a (X z))) :=
  (PrintedVacuum.binary B a hx hk).spare A C R B a dual hn hx hk

end FourierSchur.ExteriorFlow.Dock

end
end

-- Main Swap Dense
section

/-! The actual dense segment, with all finite indices recovered from
the binary request. Unused addresses are reduced modulo the real table sizes. -/
set_option autoImplicit false
set_option maxHeartbeats 540100
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 2300
noncomputable section
namespace FourierSchur.MainSwap.Dense
open Model PulseGrid
open PulseSlot.Variable PulseSlot.Variable.Physical
open Query.Wire (sites high low height ambient cutoff budget supplyBits fanAccuracy)
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet.Retained (printedIndex printed_weight weight)
open OriginalAlphabet.ActiveKeys (Stamp)
open OriginalAlphabet.RationalPair (library)
open ExteriorFlow
open ExteriorFlow.Program.Machine (groups rank domain outer_positive compile Accurate)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
open PulseCompact (defect)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete

variable {A a : ℝ} {r z : ℕ} {b : Bool}
    {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

abbrev X (z : ℕ) := z.unpair.1
abbrev target (A : ℝ) (r : ℕ) := fanAccuracy A r + 4
abbrev bank (A : ℝ) (r : ℕ) (a : ℝ) (b : Bool) :=
  All.width (budget A r) 1 (fanAccuracy A r) (target A r) a b
abbrev Table (A : ℝ) (r : ℕ) (a : ℝ) (b : Bool) := ∀ x, Circuit (bank A r a b x)
abbrev steps (A : ℝ) (r : ℕ) (a : ℝ) (b : Bool) :=
  All.outer (fanAccuracy A r) a b

abbrev passes (a : ℝ) (z : ℕ) := OriginalAlphabet.RationalPair.library.length (height z) (ambient z) a
abbrev room (N : ℕ → ℕ) (A : ℝ) (r : ℕ) (a : ℝ) (b : Bool) (z : ℕ) :=
  Dock.spare N (budget A r) 1 (fanAccuracy A r) (target A r) a b (X z) (sites z)
    (Dock.copies (target A r) a (X z))

abbrev work (N : ℕ → ℕ) (A : ℝ) (r : ℕ) (a : ℝ) (b : Bool) (z : ℕ) :=
  Packet.space (sites z) (high z) (Query.Wire.low z) (passes a z) (room N A r a b z) +
    Packet.extent (sites z) (high z) (Query.Wire.low z)

theorem fit (N : ℕ → ℕ) (A : ℝ) (r : ℕ) (a : ℝ) (b : Bool) (z : ℕ) :
    dataWidth (sites z) (high z) (Query.Wire.low z) ≤ work N A r a b z :=
  ((Packet.fit _ _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)

theorem active (ha : 0 ≤ a) (z : ℕ) :
    0 < Prepare.seed (high z+Query.Wire.low z) (passes a z) := by
  have he : bits (height z) countPower (ambient z) = high z+Query.Wire.low z :=
    Dock.split_bits (X z) (sites z)
  rw [← he]
  exact Vacua.Print.seed_total (L:=height z) (Nat.succ_pos _) ha (ambient z)

def digit (A : ℝ) (r z t : ℕ) : Fin (supplyBits A r z+2) :=
  ⟨t % (supplyBits A r z+2),Nat.mod_lt _ (Nat.succ_pos _)⟩

def index (A : ℝ) (r z t : ℕ) : Fin (All.digits (budget A r) 1 (X z)) :=
  printedIndex (digit A r z t)

def order (A : ℝ) (r : ℕ) (a : ℝ) (b : Bool) (z t : ℕ) :
    Fin (steps A r a b (X z)) :=
  ⟨t % steps A r a b (X z),Nat.mod_lt _ (outer_positive ..)⟩

def code (D : ∀ z, Circuit (N z)) (Q : Table A r a b) (z t u : ℕ) :
    Circuit (Packet.frameSize (height z) (ambient z) (sites z) (high z) (Query.Wire.low z) a
      (room N A r a b z)) :=
  Dock.code (B:=target A r) D (sites z) (Dock.labels a (X z) (sites z))
    (Dock.copies (target A r) a (X z))
    (index A r z t) (order A r a b z u) (Q (X z))

def body (D : ∀ z, Circuit (N z)) (ha : 0 ≤ a) (Q : Table A r a b) (z t u : ℕ) :
    Circuit (work N A r a b z) :=
  Packet.prepared (Query.Wire.sites_pos z) (active ha z) b (code D Q z t u)

def channel (D : ∀ z, Circuit (N z)) (ha : 0 ≤ a) (Q : Table A r a b) (z t : ℕ) :
    Circuit (dataWidth (sites z) (high z) (Query.Wire.low z) + work N A r a b z) :=
  extendCircuit (Nat.le_add_left ..)
    (Rows.rowList (cutoff z) (fit N A r a b z) (height z) (fanAccuracy A r) a b (body D ha Q z t))

theorem angle_eq (j : Fin (supplyBits A r z+2)) {u : ℕ}
    (hu : u < Rows.outer (height z) (fanAccuracy A r) a b) :
    All.angle (index A r z j.val) (order A r a b z u) =
      Rows.turn (height z) (fanAccuracy A r) a b
        (OriginalAlphabet.Retained.weight _ j * ((2^high z*2^Query.Wire.low z:ℕ):ℝ) / ambient z) u := by
  have h1 : digit A r z j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have h2 : (order A r a b z u).val = u := Nat.mod_eq_of_lt hu
  have h3 : 2^high z*2^Query.Wire.low z = 2^bits (height z) countPower (ambient z) :=
    domain (X z) (sites z)
  rw [All.angle,h2,h3]
  have h4 : All.inputTime (index A r z j.val) =
      OriginalAlphabet.Retained.weight _ j * ((2^bits (height z) countPower (ambient z):ℕ):ℝ) / ambient z := by
    change PulseSlot.Signed.weights _ (printedIndex (digit A r z j.val)) * _ / _ = _
    rw [printed_weight,h1]
    rfl
  rw [h4]
  rfl

theorem shrink (R : ℝ) {L : ℕ} (hL : 240 ≤ L) :
    3*Real.exp (-(R+4)*L) ≤ Real.exp (-(R+1+1)*L) := by
  have h : (3:ℝ) ≤ Real.exp (2*L) := by
    have ht : (240:ℝ) ≤ L := by exact_mod_cast hL
    linarith only [ht,Real.add_one_le_exp (2*L)]
  exact (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq
    ((Real.exp_add ..).symm.trans (congrArg Real.exp (by ring)))

end FourierSchur.MainSwap.Dense

end
end

-- Exterior Flow Dock Price
section

/-! The precision and control ceilings may be raised without repricing
any gate.  Convert the integer bound on the alphabet to the actual
ratio in Proposition I.1. -/
set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.ExteriorFlow.Dock
open Model (Circuit)
open QueryPhysical (Billed)
open MainSwap (library)
open MainSwap.Native (Account)
open Program.Machine (Ledger precision)
open OriginalAlphabet.PulseAddress.Bank.All (L d)
open HaarFinalParam (degree)
open PaddedPhysical (countPower)
variable {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}
    {A B a : ℝ} {x K e n T r t u b : ℕ} {S : Circuit n}

theorem larger {f : ℕ} {cs : List ℕ} (ht : u ≤ T)
    (h : Billed (library D u 0) S f cs) : Billed (library D T r) S f cs := by
  induction h with
  | gates F => exact .gates F
  | call h =>
    obtain ⟨v,hv,hw,hb,he,j,hj,hp⟩ := h
    exact .call ⟨v,hv.trans ht,hw,hb,he,j,hj.trans (Nat.zero_le r),hp⟩
  | seq _ _ h₀ h₁ => exact h₀.seq h₁

theorem ratio (hL : 240 ≤ L x) (hd : 1 ≤ d x) (he : degree countPower + 1 ≤ t)
    (hb : d x*b ≤ 4*max (d x) K*(L x)^degree countPower) :
    (b:ℝ) ≤ max 1 ((K:ℝ)/d x)*((L x)^t:ℕ) := by
  have hu : d x*b ≤ max (d x) K * (L x)^t := by
    calc
      _ ≤ 4 * max (d x) K * (L x)^degree countPower := hb
      _ ≤ L x * max (d x) K * (L x)^degree countPower :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = max (d x) K * (L x)^(degree countPower+1) := by ring
      _ ≤ max (d x) K * (L x)^t :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) he)
  have hd' : 0 < (d x:ℝ) := by exact_mod_cast (show 0 < d x from hd)
  let c := max 1 ((K:ℝ)/d x)
  have hv : ((max (d x) K:ℕ):ℝ) ≤ d x*c := by
    rw [Nat.cast_max]
    refine max_le (le_mul_of_one_le_right hd'.le (le_max_left _ _)) ?_
    rw [mul_comm]
    exact (div_le_iff₀ hd').mp (le_max_right _ _)
  apply (mul_le_mul_iff_right₀ hd').mp
  rw [← mul_assoc]
  exact (show (d x:ℝ)*b ≤ ((max (d x) K:ℕ):ℝ)*((L x)^t:ℕ) by exact_mod_cast hu).trans
    (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _))

theorem price_exact (hL : 240 ≤ L x) (hd : 1 ≤ d x) (ht : precision B a x ≤ T)
    (he : degree countPower + 1 ≤ t) (h : Ledger D e K B a x S) :
    Account D T r (fun b : ℕ => b = Program.Machine.alphabet x K ∧ (b:ℝ) ≤ max 1 ((K:ℝ)/d x)*((L x)^t:ℕ))
      (K*(L x)^e) S := by
  obtain ⟨h₀,h₁,f,hf,hfw,_,_⟩ := h
  refine ⟨f,hf,_,?_,?_,larger ht hfw⟩
  · rw [PulseSlot.Visit.parts_weight]
    exact h₀
  intro b hb
  rw [(List.mem_replicate.mp hb).2]
  exact ⟨rfl,ratio hL hd he h₁⟩

theorem price (hL : 240 ≤ L x) (hd : 1 ≤ d x) (ht : precision B a x ≤ T)
    (he : degree countPower + 1 ≤ t) (h : Ledger D e K B a x S) :
    Account D T r (fun b : ℕ => (b:ℝ) ≤ max 1 ((K:ℝ)/d x)*((L x)^t:ℕ))
      (K*(L x)^e) S := by
  obtain ⟨f,hf,cs,hc,hw,hpaid⟩ := price_exact (r:=r) hL hd ht he h
  exact ⟨f,hf,cs,hc,fun b hb => (hw b hb).2,hpaid⟩

end FourierSchur.ExteriorFlow.Dock

end
end

-- Exterior Tint Dock Print
section

/-! Binary tape generation for the physical vacuum and timed operation.
The dyadic precision is supplied by its exponent, avoiding any need
to expand the reciprocal accuracy on the binary input tape. -/
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 2000
noncomputable section
namespace FourierSchur.ExteriorFlow.Dock
open Model (Circuit dagger)
open Model.Generation (Uniform)
open SmallEraseTM (parameters)
open A2TM EffectiveLibraryBits
open EffectiveLibraryBinary (nat_sub)
open OriginalAlphabet.PulseAddress (small_width small_group slope)
open OriginalAlphabet.PulseAddress.Bank.All
open OriginalAlphabet.GridPrinter (fadd fmul)
open OriginalAlphabet.GridPrinter.Request (parse_fast)
open OriginalAlphabet.Hot.Actual (fast_length pair_nat)
open OriginalAlphabet.WalkPrinter (power_fast)
open ExteriorJoin (data issuedWidth docked)
open Program.Machine (groups rank precision precisionFactor alphabet device key)
open PulseSlot.Variable.Physical.Masked (total_fast)
open PulseSlot.Variable.Physical.Prepare (effort_fast)
open PaddedPhysical (countPower)
open HaarFinalParam (degree)
open TMAdjoint (uniform_append uniform_dagger)
variable {A C R B a : ℝ} {dual : Bool} {N X G K H : ℕ → ℕ}

variable {D : ∀ z, Circuit (N z)}

theorem PrintedVacuum.print (hv : PrintedVacuum X K G)
    {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Bank.All.width A C R B a dual z)}
    (hq : Uniform parameters _ Q) (hn : Fast N) (hf : Uniform parameters _ D)
    (hx : Fast X) (hk : Fast K) (hk₁ : ∀ z, 0 < K z) (hh : Fast H)
    {I : ∀ z, Fin (digits A C (X z))} {U : ∀ z, Fin (outer R a dual (X z))}
    (hi : Fast (fun z => (I z).val)) (hu : Fast (fun z => (U z).val)) :
    let M := fun z => W N A C R B a dual (X z) (K z) (H z) (G z)
    let V := fun z => code (B:=B) D (K z) (H z) (G z) (I z) (U z) (Q (X z))
    Fast M ∧ Uniform parameters M V ∧ Uniform parameters M (fun z => dagger (V z)) := by
  intro M V
  obtain ⟨hj,hr⟩ := digit_sizes hx hk
  let j := fun z => groups (X z) (K z)
  let w := fun z => rank (X z) (K z)
  let s := fun z => head A C R B a dual (X z)
  let m := fun z => device N B a (X z) (K z)
  have hd : Fast (fun z => ExteriorJoin.data (K z) (j z) (w z)) := total_fast hk hj.binary hr.binary
  have hb := hv.issued hx hk
  have hs : Fast s := head_fast A C R B a dual hx
  have hm : Fast m := device_fast B a hn hx hk
  have hw : Fast M := fadd hd (fadd hh (hv.spare A C R B a dual hn hx hk))
  have hy := ExteriorTint.Masked.room_fast hk hj hr
  have hl := lanes_printed hd hh hb hs hm
  have hbody := body_printed hd hh hb hs hm hy
    (fun z => Nat.add_le_add_left (ExteriorJoin.start_fit (2^j z) (w z) (G z)) _)
  have hp := hl.uniform hw hv.2
  have ht := (Program.Machine.print (I:=I) (U:=U) hq hn hf hx hk hk₁ hh hi hu).2.1
  have hc : Uniform parameters M V :=
    uniform_append (uniform_append hp (hbody.uniform hw ht)) (uniform_dagger hp)
  exact ⟨hw,hc,uniform_dagger hc⟩

theorem print
    {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Bank.All.width A C R B a dual z)}
    (hq : Uniform parameters _ Q) (hn : Fast N) (hf : Uniform parameters _ D)
    (hx : Fast X) (hk : Fast K) (hk₁ : ∀ z, 0 < K z) (hh : Fast H) (hb : Fast G)
    {I : ∀ z, Fin (digits A C (X z))} {U : ∀ z, Fin (outer R a dual (X z))}
    (hi : Fast (fun z => (I z).val)) (hu : Fast (fun z => (U z).val)) :
    let M := fun z => W N A C R B a dual (X z) (K z) (H z) (G z)
    let V := fun z => code (B:=B) D (K z) (H z) (G z) (I z) (U z) (Q (X z))
    Fast M ∧ Uniform parameters M V ∧ Uniform parameters M (fun z => dagger (V z)) :=
  (PrintedVacuum.regular hx hk hb).print (I:=I) (U:=U) hq hn hf hx hk hk₁ hh hi hu

theorem print_binary
    {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Bank.All.width A C R B a dual z)}
    (hq : Uniform parameters _ Q) (hn : Fast N) (hf : Uniform parameters _ D)
    (hx : Fast X) (hk : Fast K) (hk₁ : ∀ z, 0 < K z) (hh : Fast H)
    {I : ∀ z, Fin (digits A C (X z))} {U : ∀ z, Fin (outer R a dual (X z))}
    (hi : Fast (fun z => (I z).val)) (hu : Fast (fun z => (U z).val)) :
    let M := fun z => W N A C R B a dual (X z) (K z) (H z) (copies B a (X z))
    let V := fun z => code (B:=B) D (K z) (H z) (copies B a (X z)) (I z) (U z) (Q (X z))
    Fast M ∧ Uniform parameters M V ∧ Uniform parameters M (fun z => dagger (V z)) :=
  (PrintedVacuum.binary B a hx hk).print (I:=I) (U:=U) hq hn hf hx hk hk₁ hh hi hu

end FourierSchur.ExteriorFlow.Dock

end
end

-- Main Swap Dense Ready
section

/-! A common bank for all addresses, occupations and physical inputs.
Neither the bank nor its generator gets the active masks as parameters. -/
set_option autoImplicit false
set_option maxHeartbeats 540100
set_option maxRecDepth 9800
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 2300
noncomputable section
namespace FourierSchur.MainSwap.Dense
open Model Model.Generation PulseGrid
open SmallEraseTM (parameters)
open PulseSlot.Variable PulseSlot.Variable.Physical
open Query.Wire (sites high low height ambient cutoff budget supplyBits fanAccuracy)
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet (bill designCoefficient)
open ExteriorFlow
open ExteriorFlow.Program.Machine (groups rank domain compile Accurate Ledger Oracle generated_oracle)
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open scoped Classical

variable {A a : ℝ} {r z e : ℕ} {b : Bool}
    {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

structure Zone (A : ℝ) (r : ℕ) (a : ℝ) (z : ℕ) : Prop where
  power : (HaarFinalParam.power countPower:ℝ) ≤ a
  ready : evolutionReady a (OriginalAlphabet.PulseAddress.accuracy (target A r) a) (height z)
  positive : 1 ≤ ambient z
  dim : (ambient z:ℝ) ≤ Real.exp (a*height z)
  bound : (sites z:ℝ) ≤ Real.exp (a*height z)
  dense : 2^bits (height z) countPower (ambient z) ≤ sites z
  small : Nat.clog 2 (sites z) ≤ height z^2
  vacuum : ExteriorJoin.factor (target A r) a ≤ height z
  digits : designCoefficient a+1 ≤ height z
  turns : (2*bill (fanAccuracy A r) a)^2 ≤ height z
  full : PulseSlot.allSizes (budget A r) 1 ≤ height z
  size : 80*(a+1)+1 ≤ (height z:ℝ)
  seed : (Packet.seedFee a).eval 1 ≤ height z

theorem Zone.large (h : Zone A r a z) : 240 ≤ height z := h.ready.1
theorem Zone.nonneg (h : Zone A r a z) : 0 ≤ a := (Nat.cast_nonneg _).trans h.power

def Window (D : ∀ z, Circuit (N z)) (e : ℕ) (Q : Table A r a b) (z : ℕ) :=
  ∀ t u : ℕ,
    let x := X z
    let h := Dock.labels a x (sites z)
    let i := index A r z t
    let v := order A r a b z u
    let S := compile (B:=target A r) D (sites z) h i v (Q x)
    Ledger D e (sites z) (target A r) a x S ∧
      Accurate N (sites z) h (target A r) i v S

theorem bank_exists (A : ℝ) (r : ℕ) (b : Bool)
    (ha : (power countPower:ℝ) ≤ a) (ht : 0 < target A r) (h : Oracle D) :
    ∃ (e : ℕ) (Q : Table A r a b), Uniform parameters (bank A r a b) Q ∧
      ∀ z, Zone A r a z → Window D e Q z := by
  obtain ⟨e,Q,hq,_,hh⟩ := generated_oracle (budget A r) 1 (fanAccuracy A r) b ha ht h
  refine ⟨e,Q,hq,?_⟩
  intro z hz t u
  exact hh (x:=X z) (K:=sites z) hz.ready hz.positive hz.dim hz.bound hz.dense _ _ _

theorem Window.ledger {Q : Table A r a b} (h : Window D e Q z) (hz : Zone A r a z)
    (t u : ℕ) : Ledger D (max e 16 + 1) (sites z) (target A r) a (X z) (code D Q z t u) :=
  Dock.ledger (x:=X z) (K:=sites z) (B:=target A r) (a:=a)
    hz.large hz.dense hz.small hz.vacuum (h t u).1

end FourierSchur.MainSwap.Dense

end
end

-- Recursive Compiler Market Exact Trim
section

/-! Delete empty library occurrences, preserving the exact gate list and both resource bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.CompactSwap.Trim
open Model QueryPhysical
open TransformReduction (Machine)
open InteractionLayerNext (Printed)
open MainPhysical (access joinBank)
open MainPhysical.Digital (row_printer row_program)
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open PermutationNetwork (job)
open RecursionNodePrint (usable usable_iff)
variable {V T : Machine} {K s t e N L m d n M D : ℕ} {a : ℝ}

open RowExtension (Paid)
open RowHalvingScale (Bounded)
variable {u g P J F b c : ℕ} {δ : ℝ} {lib lib' : Library} {l : List ℕ} {z : Circuit n}

open Control

theorem preserve (h : ∀ n b U, lib n b U → U.length = 0 ∨ lib' n b U)
    (hb : Extended lib n b z) : z.length = 0 ∨ Extended lib' n b z := by
  induction hb with
  | seed hx => exact (h _ _ _ hx).imp_right Extended.seed
  | inverse hx ih =>
    rw [dagger_cost]
    exact ih.imp_right Extended.inverse
  | conjugate hx ih =>
    rw [List.length_map]
    exact ih.imp_right Extended.conjugate
  | layout e hx ih =>
    rw [place_length]
    exact ih.imp_right (Extended.layout e)

theorem trim (h : ∀ n b U, lib n b U → U.length = 0 ∨ lib' n b U)
    (hb : Billed (Extended lib) z g l) :
    ∃ k, squares k ≤ squares l ∧ (∀ b ∈ k, b ∈ l) ∧ Billed (Extended lib') z g k := by
  induction hb with
  | gates U => exact ⟨_,le_rfl,fun _ hb => hb,.gates U⟩
  | @call b U hx =>
    rcases preserve h hx with he|ha
    · exact ⟨[],Nat.zero_le _,fun _ hb => False.elim (List.not_mem_nil hb),
        he ▸ (Billed.gates (lib:=Extended lib') U)⟩
    exact ⟨_,le_rfl,fun _ hb => hb,.call ha⟩
  | seq _ _ ih ik =>
    obtain ⟨a,ha,hb,hc⟩ := ih
    obtain ⟨b,hd,he,hf⟩ := ik
    refine ⟨a++b,?_,?_,.seq hc hf⟩
    · rw [squares_append,squares_append]
      exact Nat.add_le_add ha hd
    intro x hx
    exact List.mem_append.mpr ((List.mem_append.mp hx).imp (hb x) (he x))

theorem price (h : ∀ n b U, lib n b U → U.length = 0 ∨ lib' n b U)
    (hb : Paid lib z J F a) : Paid lib' z J F a := by
  obtain ⟨j,hj,l,⟨hl,hh⟩,hp⟩ := hb
  obtain ⟨k,hk,hb,hf⟩ := trim h hp
  exact ⟨j,hj,k,⟨hk.trans hl,fun b h => hh b (hb b h)⟩,hf⟩

end FourierSchur.RecursiveCompiler.CompactSwap.Trim

end
end

-- Recursive Compiler Market By Cap Base
section

/-! Only the active capacities up to the root need a bank. Every bank obeys the square constraint on the shape of its request. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Selective
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Type} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)

open RowRecursionPrint.Stage (allowance)
open RowExtension (Paid)
open Ledger (serial spectator)
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}
open MainPhysical (Ordered access joinBank)
open Splice (gap peak)
variable {table : ℕ → ℕ → ℕ → Library}

def InstalledAt (V : Machine) (table : ℕ → ℕ → ℕ → Library) (t L M : ℕ) :=
  ∀ D : ℕ, 0<M → 1≤D → M≤D^2 → (D:ℝ)≤Real.exp (L^2:ℕ) →
    ∃ G R δ, G≤(L^2)^t ∧ InteractionLayerNext.Installed V (joinBank table (L^2)) (L^2) M D G R δ

structure Context (V T : Machine) (table : ℕ → ℕ → ℕ → Library) (t K e L m d : ℕ) (α : ℝ) : Prop where
  printed : Printed T
  ordered : Ordered V T t K e
  loaded : ∀ {M}, M≤m → InstalledAt V table t L M
  large : 100≤L
  positive : 1≤d
  narrow : d≤m
  finite : m≤4^L
  bounded : (m:ℝ)≤Real.exp L
  accuracy : 0<α
  clock : Permutation.start K ⌈α⌉₊ 2 ≤ L

variable (env : Context V T table t K e L m d α)
include env

theorem area (hu : u≤m) (hw : w≤m) : ((u*w:ℕ):ℝ) ≤ Real.exp (2*L) := by
  rw [two_mul,Real.exp_add,Nat.cast_mul]
  exact mul_le_mul ((Nat.cast_le.mpr hu).trans env.bounded) ((Nat.cast_le.mpr hw).trans env.bounded)
    (by positivity) (Real.exp_pos _).le

theorem clocks : K≤L^2 ∧ (α+1)*L ≤ ((L^2:ℕ):ℝ) ∧
    840+5*2+(α+1)≤(L:ℝ) ∧ (m:ℝ)≤Real.exp (L^2:ℕ) := by
  obtain ⟨k,_,g⟩ := Permutation.stages env.clock
  have b : α≤(⌈α⌉₊:ℝ) := Nat.le_ceil _
  have c : α+1≤(L:ℝ) := by linarith
  refine ⟨k,?_,by linarith,env.bounded.trans (Real.exp_le_exp.mpr ?_)⟩
  · rw [Nat.cast_pow,pow_two]
    exact mul_le_mul_of_nonneg_right c (by positivity)
  · exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) L

theorem dimension (x : Input L M u s w) (h : M≤m) :
    ((s+w:ℕ):ℝ) ≤ Real.exp (L^2:ℕ) := by
  have a : (s:ℝ)+w ≤ 5*(m:ℝ) := by
    exact_mod_cast (show s+w≤5*m by have := x.site;have := x.upper;have := x.narrow;omega)
  have l : 100≤(L:ℝ) := by exact_mod_cast env.large
  have b : 5≤Real.exp L := by linarith [Real.add_one_le_exp (L:ℝ)]
  rw [Nat.cast_add,Nat.cast_pow]
  refine a.trans ((mul_le_mul b env.bounded (by positivity) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)

open Branch (raise_four height)

theorem bank (x : Input L M u s w) (h : M≤m) :
    ∃ G R θ, G ≤ (L^2)^t ∧ InteractionLayerNext.Installed V (joinBank table (L^2))
      (L^2) M (s+w) G R θ := by
  have p := (RowRecursionPrice.scale x).2.2.2
  have b : 1≤s+w := by have := x.extend;omega
  have ha : M≤(s+w)^2 := x.area.trans (by rw [sq];exact Nat.mul_le_mul (by omega) (by omega))
  exact env.loaded h _ p b ha (dimension env x h)

theorem ledger (x : Input L M u s w) (h : M≤m) (hw : w≤d) :
    Ledger.four T (joinBank table (L^2)) (M*(L^2)^e) (peak L m d e)
      (pack (L^2) L M u s w) := by
  obtain ⟨a,b,_,c⟩ := clocks env
  obtain ⟨G,R,θ,g,v⟩ := bank env x h
  exact raise_four (height x hw h e) (Ledger.issue env.printed env.ordered a x env.accuracy b
    ((Nat.cast_le.mpr h).trans c) (dimension env x h) g v)

end FourierSchur.RecursiveCompiler.Substitution.Selective

end
end

-- Recursive Compiler Market Listing
section

/-! Chronological instruction sequences with offsets and direction, parameterized by a decoder. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

namespace Listing
open Roll (Feeds)
abbrev Token := Bool × ℕ × ℕ × ℕ
abbrev Word := ℕ → Bool → List Token

def atom (i q : ℕ) : Word := fun o b => [(b,o,i,q)]
def concatenate (u v : Word) : Word :=
  fun o b => if b then v o b ++ u o b else u o b ++ v o b
def shift (p : ℕ) (u : Word) : Word := fun o b => u (o+p) b
def invert (u : Word) : Word := fun o b => u o (!b)

def Represents (T : Machine) (read : Token → List ℕ) (u : Word) (E : Cell) :=
  ∀ o b, Feeds T ((u o b).flatMap read) o (directed E b)

variable {read : Token → List ℕ} {u v : Word}

theorem Represents.chain (f : Represents T read u E) (g : Represents T read v F) :
    Represents T read (concatenate u v) (InteractionLayerNext.chain E F) := by
  intro o b
  cases b
  · simp only [concatenate,Bool.false_eq_true,if_false,List.flatMap_append]
    exact (f o false).seq (g o false)
  · simp only [concatenate,if_true,List.flatMap_append]
    change Feeds _ _ _ (undo _)
    rw [Roll.inverse_chain]
    exact (g o true).seq (f o true)

theorem Represents.leave (f : Represents T read u E) (p : ℕ) :
    Represents T read (shift p u) (RecursiveCompiler.leave p E) := by
  intro o b
  cases b
  · exact Roll.Feeds.shift (f (o+p) false)
  · change Feeds _ _ _ (undo _)
    rw [Roll.inverse_leave]
    exact Roll.Feeds.shift (f (o+p) true)

theorem Represents.adjoint (f : Represents T read u E) :
    Represents T read (invert u) (undo E) := by
  intro o b
  cases b
  · exact f o true
  · change Feeds _ _ _ (undo (undo _))
    rw [Roll.inverse_twice]
    exact f o false

theorem Represents.direction (f : Represents T read u E) (rev : Bool) :
    Represents T read (if rev then invert u else u) (directed E rev) := by
  cases rev
  · exact f
  · exact f.adjoint

theorem singleton {q : ℕ}
    (h : ∀ b o, Feeds T (read (b,o,i,q)) o (directed E b)) :
    Represents T read (atom i q) E := by
  intro o b
  simpa only [atom,List.flatMap_cons,List.flatMap_nil,List.append_nil] using h b o

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Sum
section

/-! The total charge on direct children, with each repeated call counted. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

open RecursionNode (fourierChildren requestList charges Weighted range_billed range_charge)
open RowExtension (Paid)
open QueryPhysical
variable {P g : ℕ} {p : ℝ}

theorem total_bound {s M : ℕ} {qs : List (ℕ × ℕ)}
    (h : ∀ x ∈ qs, (X x.1 x.2).2.length ≤ s*x.1)
    (hw : 2*(qs.map Prod.fst).sum ≤ M) :
    (qs.map (lengths X)).sum*2 ≤ s*M := by
  have aux (ys : List (ℕ × ℕ)) (ha : ∀ x ∈ ys, (X x.1 x.2).2.length ≤ s*x.1) :
      (ys.map (lengths X)).sum ≤ s*(ys.map Prod.fst).sum := by
    induction ys with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (ha x List.mem_cons_self) (ih (fun y hy => ha y (List.mem_cons_of_mem x hy)))
  calc
    _ ≤ (s*(qs.map Prod.fst).sum)*2 := Nat.mul_le_mul_right 2 (aux qs h)
    _ = s*(2*(qs.map Prod.fst).sum) := by ring
    _ ≤ _ := Nat.mul_le_mul_left s hw

theorem made {U : Circuit n} {b v : ℕ} {H S Z : ℝ}
    (hc : Paid lib U (b+v) b H) (hp : 0≤p) (hz : 0≤Z)
    (hw : Weighted lib (charges p Z)) (hh : H ≤ S) :
    U.length ≤ b*(1+⌈S^p*Z⌉₊)+v := by
  obtain ⟨j,hj,l,⟨hs,hr⟩,hf⟩ := hc
  have h := QueryPhysical.priced (range_charge (H:=S) hp hz hw.extend)
    (range_billed hf (fun a h => (hr a h).trans hh))
  rw [Nat.mul_add,Nat.mul_one]
  exact h.trans ((Nat.add_le_add hj (Nat.mul_le_mul_right _ hs)).trans (by omega))

theorem width_step {a w : ℕ} (hm : a≤m) (hw : w≤d) :
    peak L a w e ≤ peak L m d e := by
  apply (Tree.peak_mono hm).trans
  unfold peak
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (min_le_min (Nat.cast_le.mpr hw) le_rfl) (by norm_num)) (by positivity)

end FourierSchur.RecursiveCompiler.Substitution

end
end
