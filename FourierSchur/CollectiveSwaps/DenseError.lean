import FourierSchur.ExteriorPowers.ExteriorFlowDockCode
import FourierSchur.ExteriorPowers.ExteriorFlowDockActive
import FourierSchur.ExteriorPowers.ExteriorFlowFixed
import FourierSchur.SparsePulses.SampleFull
import FourierSchur.PulseCircuits.PortIntro
import FourierSchur.CollectiveSwaps.Outer
import FourierSchur.Hecke.BasisChange
import FourierSchur.CollectiveSwaps.WideOutput

-- Main Swap Dense Error
section

/-! The full operator error on the space of masks and inactive letters. -/
set_option autoImplicit false
set_option maxHeartbeats 272000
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

open OriginalAlphabet.ActiveKeys (Stamp)
open OriginalAlphabet.Retained (weight weight_bound)
open Query.Wire (ambient_fits cutoff_fits sites_pos)
open PulseCompact (defect)
attribute [local instance 9000] HaarLoops.space_complete

attribute [local irreducible] All.L All.d
theorem Window.steps_ok {Q : Table A r a b} (h : Window D e Q z) (hz : Zone A r a z)
    (t u : ℕ) (v : Sectors (high z) (Query.Wire.low z) (sites z)) (hv : permitted v) :
    Packet.Steps (Dock.split_bits (X z) (sites z)) (domain (X z) (sites z)) hz.large b
      (Stamp.entry v) (Stamp.exitWord v)
      (All.angle (index A r z t) (order A r a b z u))
      (Real.exp (-(fanAccuracy A r+1+1)*height z)) (code D Q z t u) := by
  intro ψ hψ
  have hy := Dock.action_active (x:=X z) (K:=sites z) (a:=a)
    hz.large hz.dense hz.bound (h t u).2
    hv.1 hv.2 (Stamp.entry v) (Stamp.exitWord v) ψ hψ
  have paid := hy.1.trans (mul_le_mul_of_nonneg_right (shrink (fanAccuracy A r) hz.large) (norm_nonneg ψ))
  dsimp +instances only [code,room,OriginalAlphabet.VacuumGrid.target,Packet.frameSize,Packet.keySize,
    Query.Wire.high,Query.Wire.low,passes,height,ambient,field,X,
    PulseSlot.Variable.Physical.Masked.total, Dock.labels,Dock.W,groups,rank,
    ExteriorJoin.data] at paid ⊢
  with_reducible_and_instances exact paid

theorem Window.defect_at {Q : Table A r a b} (h : Window D e Q z) (hz : Zone A r a z)
    (t : Fin (supplyBits A r z+2)) (u : ℕ)
    (hu : u < Rows.outer (height z) (fanAccuracy A r) a b)
    (x : inputs (high z) (Query.Wire.low z) (sites z)) (hx : ‖x‖ = 1) :
    let y := OriginalAlphabet.Retained.weight _ t*((2^high z*2^Query.Wire.low z:ℕ):ℝ)/ambient z
    let s := Rows.turn (height z) (fanAccuracy A r) a b y u
    ‖defect (body D hz.nonneg Q z t.val u) (fit N A r a b z) (state x)
      (state (evolveAt b s x))‖ ≤ Real.exp (-(fanAccuracy A r+1+1)*height z) := by
  have prepared_unit (K p w L D m : ℕ) (nk : 0<K)
      (he : bits L countPower D=p+w) (e : 2^p*2^w=2^bits L countPower D)
      (hL : 240≤L) (ha : 0≤a) (δ y s : ℝ) (hδ : 0≤δ)
      (U : Circuit (Packet.frameSize L D K p w a m))
      (hs : ∀ i : Sectors p w K, permitted i →
        Packet.Steps he e hL b (Stamp.entry i) (Stamp.exitWord i) y δ U)
      (hp : 0 < Prepare.seed (p+w) (OriginalAlphabet.RationalPair.library.length L D a))
      (W : ℕ) (Z : Circuit W) (hf : dataWidth K p w ≤ W)
      (hW : W = Packet.frameSize L D K p w a m + Packet.extent K p w)
      (hZ : HEq Z (Packet.prepared nk hp b U))
      (v : inputs p w K) (hv : ‖v‖=1) (hy : y=s) :
      ‖defect Z hf (state v) (state (evolveAt b s v))‖ ≤ δ := by
    subst W
    subst s
    cases eq_of_heq hZ
    have h₁ := (Packet.prepared_active nk he e hL ha b hδ hs v).1
    rw [hv,one_mul] at h₁
    exact h₁
  intro y s
  have go := prepared_unit (sites z) (high z) (Query.Wire.low z) (height z) (ambient z)
    (room N A r a b z) (sites_pos z) (Dock.split_bits (X z) (sites z)) (domain (X z) (sites z))
    hz.large hz.nonneg (Real.exp (-(fanAccuracy A r+1+1)*height z))
    (All.angle (index A r z t.val) (order A r a b z u)) s (Real.exp_pos _).le
    (code D Q z t.val u) (h.steps_ok hz t.val u) (active hz.nonneg z)
    (work N A r a b z) (body D hz.nonneg Q z t.val u) (fit N A r a b z) rfl HEq.rfl
    x hx (angle_eq (z:=z) (a:=a) (b:=b) t hu)
  with_reducible_and_instances exact go

theorem Window.correct {Q : Table A r a b} (h : Window D e Q z) (hz : Zone A r a z)
    (t : Fin (supplyBits A r z+2))
    (hc : Restrict.Fits (high z) (Query.Wire.low z) (sites z) (cutoff z) (ambient z))
    (v : Restrict.Raw (high z) (Query.Wire.low z) (sites z) (cutoff z) (ambient z)) :
    let E := packet (cutoff_fits z) (ambient_fits z) hc
    ‖defect (channel D hz.nonneg Q z t.val) (Nat.le_add_right _ (work N A r a b z))
        (E v) (E (Restrict.act b (OriginalAlphabet.Retained.weight _ t) v))‖ ≤ ‖v‖*Real.exp (-(fanAccuracy A r)*height z) := by
  have hs : 2^high z*2^Query.Wire.low z = 2^bits (height z) countPower (ambient z) :=
    domain (X z) (sites z)
  have he : ((2^high z*2^Query.Wire.low z:ℕ):ℝ) ≤ Real.exp ((a+1)*height z) := by
    rw [hs]
    exact (HaarFinalParam.padded_size hz.large hz.power hz.dim).2.2
  intro E
  have local_rows (p w K L D n j : ℕ) (B t : ℝ)
      (hj : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Restrict.Fits p w K j D)
      (e : dataWidth K p w ≤ n) (hL : 240 ≤ L) (hd : 1 ≤ D)
      (hs : 2^p*2^w = 2^bits L countPower D)
      (hs' : ((2^p*2^w:ℕ):ℝ) ≤ Real.exp ((a+1)*L))
      (ht : |t| ≤ 1) (he : (2*bill B a)^2 ≤ L)
      (U : ℕ → Circuit n)
      (hu : ∀ i < Rows.outer L B a b, ∀ x : inputs p w K, ‖x‖ = 1 →
        let y := t*((2^p*2^w:ℕ):ℝ)/D
        let s := Rows.turn L B a b y i
        ‖defect (U i) e (state x) (state (evolveAt b s x))‖ ≤
          Real.exp (-(B+1+1)*L)) (x : Restrict.Raw p w K j D)
      (Z : Circuit (dataWidth K p w + n))
      (hZ : Z = extendCircuit (Nat.le_add_left ..) (Rows.rowList j e L B a b U)) :
      ‖defect Z (Nat.le_add_right _ n) (packet hj hw hc x)
        (packet hj hw hc (Restrict.act b t x))‖ ≤ ‖x‖ * Real.exp (-B*L) := by
    subst Z
    have hh := Rows.rows hj hw hc e hL hd hs hs' ht he U hu x
    have hx := extend_defect e (Nat.le_add_left _ (dataWidth K p w))
      (Rows.rowList j e L B a b U) (packet hj hw hc x)
      (packet hj hw hc (Restrict.act b t x))
    exact hx.le.trans hh
  have hh := local_rows (high z) (Query.Wire.low z) (sites z) (height z) (ambient z)
    (work N A r a b z) (cutoff z) (fanAccuracy A r) (OriginalAlphabet.Retained.weight _ t)
    (cutoff_fits z) (ambient_fits z) hc (fit N A r a b z)
    hz.large hz.positive hs he (weight_bound _ t) hz.turns
    (body D hz.nonneg Q z t.val) (h.defect_at hz t) v
    (channel D hz.nonneg Q z t.val) rfl
  with_reducible_and_instances exact hh

def channels (D : ∀ z, Circuit (N z)) (ha : 0 ≤ a) (Q : ∀ b, Table A r a b) :
    Native.Rows (work N A r a) := fun b => channel D ha (Q b)

theorem works {E : Bool → ℕ} {Q : ∀ b, Table A r a b}
    (h : ∀ b, Window D (E b) (Q b) z) (hz : Zone A r a z) :
    Native.Works A r z (channels D hz.nonneg Q) :=
  by
    have lift_bound {m n : ℕ} {C : Circuit n} {x y : Space m} {δ : ℝ}
        {e : m ≤ n} (hv : ‖defect C e x y‖ ≤ δ) {Z : Circuit n} (eq : Z = C)
        (f : m ≤ n) : ‖defect Z f x y‖ ≤ δ := by
      subst Z
      exact hv
    intro b t hc v
    have hh := Window.correct (h b) hz t hc v
    refine lift_bound hh (Z:=channels D hz.nonneg Q b z t.val) rfl _

end FourierSchur.MainSwap.Dense

end
end

-- Main Swap Dense Cost
section

/-! A common alphabet per request, even after all signed rows and their inverses. -/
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

open ExteriorFlow.Program.Machine (alphabet precision)
open HaarFinalParam (degree)
open Native (Account)
variable {t T R : ℕ}

def cap (z t b : ℕ) :=
  b = ExteriorFlow.Program.Machine.alphabet (X z) (sites z) ∧ (b:ℝ) ≤
    max 1 ((sites z:ℝ)/ambient z)*((height z)^t:ℕ)

def charge (a : ℝ) (e : ℕ) := max (max e 16+1) ((Packet.seedFee a).natDegree+1)+1
def fee (A : ℝ) (r : ℕ) (a : ℝ) (e : ℕ) := bill (fanAccuracy A r) a+charge a e+12

theorem Zone.seed_fee (hz : Zone A r a z) :
    (Packet.seedFee a).eval (height z) ≤ (height z)^((Packet.seedFee a).natDegree+1) := by
  rw [pow_succ']
  exact (polynomial_bound _ ((show 1 ≤ 240 by decide).trans hz.large)).trans
    (Nat.mul_le_mul_right _ hz.seed)

theorem add_rates {x y L K m n : ℕ} (hL : 2 ≤ L) (hx : x ≤ L^m) (hy : y ≤ L^n) :
    K*x+K*y ≤ K*L^(max m n+1) := by
  have hh : 1 ≤ L := by omega
  rw [← Nat.mul_add,pow_succ']
  apply Nat.mul_le_mul_left
  calc
    _ ≤ L^max m n + L^max m n := Nat.add_le_add
      (hx.trans (Nat.pow_le_pow_right hh (le_max_left ..)))
      (hy.trans (Nat.pow_le_pow_right hh (le_max_right ..)))
    _ ≤ _ := by rw [← two_mul]; exact Nat.mul_le_mul_right _ hL

theorem Window.body_bill {Q : Table A r a b} (h : Window D e Q z) (hz : Zone A r a z)
    (ht : ExteriorFlow.Program.Machine.precision (target A r) a (X z) ≤ T) (he : degree countPower+1 ≤ t)
    (i u : ℕ) : Account D T R (cap z t) (sites z*height z^charge a e)
      (body D hz.nonneg Q z i u) := by
  have hb := Dock.price_exact (r:=R) (x:=X z) (K:=sites z)
    hz.large hz.positive ht he (h.ledger hz i u)
  have hc := Packet.prepared_cost (Query.Wire.sites_pos z) (Dock.split_bits (X z) (sites z))
    hz.large hz.power hz.dim b (U:=code D Q z i u) hb
  exact hc.mono (add_rates ((show 2 ≤ 240 by decide).trans hz.large) le_rfl hz.seed_fee)

theorem Window.channel_bill {Q : Table A r a b} (h : Window D e Q z) (hz : Zone A r a z)
    (ht : ExteriorFlow.Program.Machine.precision (target A r) a (X z) ≤ T) (he : degree countPower+1 ≤ t)
    (i : ℕ) : Account D T R (cap z t) (sites z*height z^fee A r a e)
      (channel D hz.nonneg Q z i) := by
  have h₀ : 1 ≤ high z + Query.Wire.low z := by
    have hh : bits (height z) countPower (ambient z) = high z + Query.Wire.low z :=
      Dock.split_bits (X z) (sites z)
    rw [← hh]
    exact (show 1 ≤ 3 by decide).trans (Vacua.Print.walk_bits (Nat.succ_pos _) _ _)
  have hw : high z+Query.Wire.low z+1 ≤ height z^2 := Rows.digit_bound hz.large hz.power hz.dim
    (Dock.split_bits (X z) (sites z)) hz.digits
  have hb := Rows.account (R:=R) (A:=fanAccuracy A r) (a:=a)
    h₀ (fit N A r a b z) (cutoff z) b (body D hz.nonneg Q z i) (charge a e)
    (fun u _ => h.body_bill hz ht he i u)
    hz.large hz.positive (domain (X z) (sites z)) hw
  exact hb.place _

def envelope (A : ℝ) (r : ℕ) (a : ℝ) (E : Bool → ℕ) :=
  max (fee A r a (E true)) (fee A r a (E false))

theorem paid {E : Bool → ℕ} {Q : ∀ b, Table A r a b} (hA : 0 ≤ A)
    (h : ∀ b, Window D (E b) (Q b) z) (hz : Zone A r a z)
    (ht : ExteriorFlow.Program.Machine.precision (target A r) a (X z) ≤ T) (he : degree countPower+1 ≤ t) :
    let c := Native.emit hA r (work N A r a) (channels D hz.nonneg Q) z
    Query.Wire.nativeWorks c (Query.Wire.precision A r z) (sites z) (cutoff z) (ambient z)
        (Real.exp (-(budget A r)*height z)) ∧
      Native.Receipt D T R (cap z t) (sites z*height z^(envelope A r a E+8)) c := by
  refine Native.paid hA hz.full hz.large hz.power hz.size hz.dim (works h hz) ?_
  intro b j
  refine ((h b).channel_bill hz ht he j.val).mono ?_
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right ((show 1 ≤ 240 by decide).trans hz.large)
  cases b
  · exact le_max_right ..
  exact le_max_left ..

end FourierSchur.MainSwap.Dense

end
end

-- Main Swap Dense Print
section

/-! Uniform binary generation from the problem key down to each physical gate. -/
set_option autoImplicit false
set_option maxHeartbeats 223000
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

open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd)
open SmallUniform (indexed)
open Query.Wire (sites_fast high_fast low_fast height_fast ambient_fast cutoff_fast
  supplyBits_fast sites_pos)
open ExteriorFlow.Program.Machine (outer_fast)

attribute [local irreducible] All.L All.d
theorem field_fast : Fast (fun z => 2^Query.Wire.high z*2^Query.Wire.low z) := by
  have he : (fun z => 2^Query.Wire.high z*2^Query.Wire.low z) =
      (fun z => 2^field (X z)) := funext fun z => domain (X z) (sites z)
  rw [he]
  exact (OriginalAlphabet.WalkPrinter.power_fast (fast_const 2) small_field).comp TMPair.unpair.fst

theorem plan {Y : ℕ → ℕ} (hy : Fast Y) :
    Rows.Plan (fun z => sites (Y z)) (fun z => Query.Wire.high (Y z)) (fun z => Query.Wire.low (Y z))
      (fun z => cutoff (Y z)) :=
  ⟨sites_fast.comp hy,high_fast.comp hy,low_fast.comp hy,cutoff_fast.comp hy,field_fast.comp hy⟩

theorem room_fast (A : ℝ) (r : ℕ) (a : ℝ) (b : Bool) (hn : Fast N) :
    Fast (room N A r a b) :=
  Dock.spare_binary _ _ _ _ _ _ hn TMPair.unpair.fst sites_fast

theorem passes_fast (a : ℝ) : Fast (passes a) :=
  OriginalAlphabet.Hot.Actual.fast_length a height_fast ambient_fast

theorem work_fast (A : ℝ) (r : ℕ) (a : ℝ) (b : Bool) (hn : Fast N) :
    Fast (work N A r a b) := by
  have ht := Masked.total_fast sites_fast high_fast low_fast
  have hl := Dock.labels_fast a TMPair.unpair.fst sites_fast
  have hf := (plan (fast_id (α:=ℕ))).width
  exact fadd (fadd ht (fadd hl (room_fast A r a b hn))) (fadd hf (fast_const 1))

theorem body_uniform {Q : Table A r a b} (ha : 0 ≤ a) (hq : Uniform parameters _ Q)
    (hn : Fast N) (hd : Uniform parameters _ D)
    {Y T V : ℕ → ℕ} (hy : Fast Y) (ht : Fast T) (hv : Fast V) :
    Uniform parameters (fun z => work N A r a b (Y z))
      (fun z => body D ha Q (Y z) (T z) (V z)) := by
  let I := fun z => index A r (Y z) (T z)
  let U := fun z => order A r a b (Y z) (V z)
  have hx : Fast (fun z => X (Y z)) := TMPair.unpair.fst.comp hy
  have hk := sites_fast.comp hy
  have mod_fast {f g : ℕ → ℕ} (hf : Fast f) (hg : Fast g) :
      Fast (fun z => f z % g z) := TMDiv.nat_mod.comp (hf.pair hg)
  have hi : Fast (fun z => (I z).val) := by
    dsimp only [I,index,digit,OriginalAlphabet.Retained.printedIndex,Fin.castSucc]
    exact mod_fast ht (fadd ((supplyBits_fast A r).comp hy) (fast_const 2))
  have hu : Fast (fun z => (U z).val) := by
    dsimp only [U,order,steps]
    exact mod_fast hv ((outer_fast (fanAccuracy A r) a b).comp hx)

  have hbase := Dock.print_binary (I:=I) (U:=U) hq hn hd hx hk (fun z => sites_pos (Y z))
    (Dock.labels_fast a hx hk) hi hu
  have hp := (Packet.prepared_uniform hk (high_fast.comp hy) (low_fast.comp hy)
    ((passes_fast a).comp hy) ((room_fast A r a b hn).comp hy) (fast_const b)
    (fun z => sites_pos (Y z)) (fun z => active ha (Y z))
    (U:=fun z => code D Q (Y z) (T z) (V z)) hbase.2.1).2.1
  dsimp +instances only [body,work] at hp ⊢
  with_reducible_and_instances exact hp

theorem channel_uniform {Q : Table A r a b} (ha : 0 ≤ a) (hq : Uniform parameters _ Q)
    (hn : Fast N) (hd : Uniform parameters _ D) :
    Uniform parameters _ (indexed (channel D ha Q)) := by
  let E := fun z : ℕ => body D ha Q z.unpair.1 z.unpair.2
  have hE : Uniform parameters _ (indexed E) :=
    body_uniform ha hq hn hd (TMPair.unpair.fst.comp TMPair.unpair.fst)
      (TMPair.unpair.snd.comp TMPair.unpair.fst) TMPair.unpair.snd
  have hl : ∀ z u, 0 < (E z u).length :=
    fun z u => Packet.prepared_pos (sites_pos _) (active ha _) b (code D Q _ _ u)
  have hy := plan TMPair.unpair.fst
  have hw := (work_fast A r a b hn).comp TMPair.unpair.fst
  have h := hy.generate hw (height_fast.comp TMPair.unpair.fst)
    (fun z => fit N A r a b z.unpair.1) (fanAccuracy A r) a b hE hl
  exact extend_uniform (fadd hy.width hw) (fun _ => Nat.le_add_left ..) h

def output (D : ∀ z, Circuit (N z)) (hA : 0 ≤ A) (ha : 0 ≤ a) (Q : ∀ b, Table A r a b)
    (z : ℕ) : Σ n, Circuit n :=
  ⟨_,Native.emit hA r (work N A r a) (channels D ha Q) z⟩

theorem output_generated {Q : ∀ b, Table A r a b} (hA : 0 ≤ A) (ha : 0 ≤ a)
    (hq : ∀ b, Uniform parameters _ (Q b)) (hn : Fast N) (hd : Uniform parameters _ D) :
    Digit.Unified.Generated (output D hA ha Q) :=
  by
    have hh := Native.emit_uniform hA r (V:=channels D ha Q)
      (fun b => work_fast A r a b hn) (fun b => channel_uniform ha (hq b) hn hd)
    dsimp +instances only [Digit.Unified.Generated,output] at hh ⊢
    with_reducible_and_instances exact hh

end FourierSchur.MainSwap.Dense

end
end

-- Main Swap Dense Run
section

/-! One binary family, uniform in request, dimension and precision. -/
set_option autoImplicit false
set_option maxHeartbeats 117000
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

open EffectiveLibraryBits QueryPhysical
open OriginalAlphabet.PulseAddress (accuracy accuracy_large)
open ExteriorFlow.Program.Machine (precision)
open HaarFinalParam (degree)

def threshold (A : ℝ) (r : ℕ) (a : ℝ) :=
  evolutionThreshold a (accuracy (target A r) a) +
    ExteriorJoin.factor (target A r) a + (designCoefficient a+1) +
      (2*bill (fanAccuracy A r) a)^2 + PulseSlot.allSizes (budget A r) 1 + (Packet.seedFee a).eval 1

theorem target_pos (hA : 0 ≤ A) (r : ℕ) : 0 < target A r := by
  have h : Query.requested (A+4) r ≤ budget A r :=
    PulseSlot.WithBank.aim_le _ _
  have hb := (Query.request_pos (show 0 ≤ A+4 by linarith) r).trans_le h
  unfold target fanAccuracy
  positivity

theorem zone (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hL : threshold A r a ≤ height z) (hd : 1 ≤ ambient z)
    (hd' : (ambient z:ℝ) ≤ Real.exp (a*height z))
    (hk : (sites z:ℝ) ≤ Real.exp (a*height z))
    (hs : 2^bits (height z) countPower (ambient z) ≤ sites z) : Zone A r a z := by
  unfold threshold at hL
  have hr := (evolution_bounds a (accuracy (target A r) a) (height z)).mp (by omega)
  have hh := (size_parameters ha ((target_pos hA r).trans_le (accuracy_large _ _))
    hr hd' hk).2.1
  exact ⟨ha,hr,hd,hd',hk,hs,hh,by omega,by omega,by omega,by omega,hr.2.1,by omega⟩

def Good (D : ∀ z, Circuit (N z)) (A : ℝ) (r : ℕ) (a : ℝ) (e : ℕ)
    (V : ℕ → Σ n, Circuit n) :=
  ∀ z, Zone A r a z → ∀ T, ExteriorFlow.Program.Machine.precision (target A r) a (X z) ≤ T → ∀ R,
    Query.Wire.nativeWorks (V z).2 (Query.Wire.precision A r z) (sites z)
      (cutoff z) (ambient z) (Real.exp (-(budget A r)*height z)) ∧
    ∃ n ≤ sites z*height z^e, ∃ l, Billed (MainSwap.library D T R) (V z).2 n l ∧
      Billed (MainSwap.library D T R) (dagger (V z).2) n l ∧
      squares l ≤ sites z*height z^e ∧ ∀ b ∈ l, cap z e b

attribute [local irreducible] All.L All.d
theorem run_with_width (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (hn : Fast N) (hd : Uniform parameters N D) (ho : Oracle D) :
    ∃ (V : ℕ → Σ n, Circuit n) (t : ℕ), degree countPower+1 ≤ t ∧
      Digit.Unified.Generated V ∧ (∀ z, (V z).1 = Native.span A r (work N A r a) z) ∧
      Good D A r a t V := by
  choose E Q hq hh using fun b => bank_exists A r b ha (target_pos hA r) ho
  have ha' : 0 ≤ a := (Nat.cast_nonneg _).trans ha
  let t := max (envelope A r a E + 8) (degree countPower+1)
  have ht : degree countPower + 1 ≤ t := le_max_right ..
  refine ⟨output D hA ha' Q,t,ht,output_generated hA ha' hq hn hd,fun _ => rfl,?_⟩
  intro z hz T hT R
  dsimp only [output]
  obtain ⟨ha₀,hp⟩ := paid (R:=R) hA (fun b => hh b z hz) hz hT ht
  obtain ⟨n,hn',l,hb,hc,hs,hcap⟩ := hp.uniform (fun _ hm => hm.1)
  have hf : sites z*height z^(envelope A r a E + 8) ≤ sites z*height z^t :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      ((show 1 ≤ 240 by decide).trans hz.large) (le_max_left ..))
  exact ⟨ha₀,n,hn'.trans hf,l,hb,hc,hs.trans hf,hcap⟩

theorem run (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (hn : Fast N) (hd : Uniform parameters N D) (ho : Oracle D) :
    ∃ (V : ℕ → Σ n, Circuit n) (t : ℕ), degree countPower+1 ≤ t ∧
      Digit.Unified.Generated V ∧ Good D A r a t V := by
  obtain ⟨V,t,ht,hg,_,h⟩ := run_with_width hA r ha hn hd ho
  exact ⟨V,t,ht,hg,h⟩

end FourierSchur.MainSwap.Dense

end
end

-- Exterior Flow Fixed Window
section

/-! The clock level and the alphabet are properties of a request.
Every signed digit, every orientation and every Haar label asks for
precisely the same exchange. This also holds for their adjoints. -/
set_option autoImplicit false
set_option maxHeartbeats 540100
set_option maxRecDepth 9800
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 2300
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange
open Model (Circuit)
open Model.Generation (Uniform)
open SmallEraseTM (parameters)
open PulseSlot.Variable.Physical.Query.Wire (sites ambient height budget fanAccuracy)
open MainSwap.Dense (X target Zone Window Table bank channel body)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open Program.Machine (precision alphabet key generated_table alphabet_min)
open OriginalAlphabet.PulseAddress.Bank.All (L)
open ExteriorJoin (SwapAction)
variable {A a : ℝ} {r z : ℕ} {b : Bool}
    {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

def time (A : ℝ) (r : ℕ) (a : ℝ) (z : ℕ) := precision (target A r) a (X z)
def dim (z : ℕ) := alphabet (X z) (sites z)

def Ready (D : ∀ z, Circuit (N z)) (t : ℕ) :=
  ∀ b : ℕ, 2 ≤ b → (b:ℝ) ≤ Real.exp t →
    SwapAction (D (Nat.pair b t)) (32*t) (b^2) b (Real.exp (-(t:ℝ)))

theorem device (hz : Zone A r a z) (h : Ready D (time A r a z)) :
    SwapAction (D (key (target A r) a (X z) (sites z))) (32*time A r a z)
      ((dim z)^2) (dim z) (Real.exp (-(time A r a z:ℝ))) := by
  have he := (Program.size_device (x:=X z) (K:=sites z) (w:=Program.Machine.rank (X z) (sites z))
    (target A r) hz.large hz.bound rfl hz.dense).2.1
  exact h (dim z) (alphabet_min _ _) he

theorem ready_freeze {t : ℕ} (h : Ready D t) : Ready (freeze D t) t := by
  intro b hb he
  rw [freeze_at]
  exact h b hb he

theorem window (hA : 0 ≤ A) (r : ℕ) (b : Bool) (ha : (power countPower:ℝ) ≤ a) :
    ∃ (e : ℕ) (Q : Table A r a b), Uniform parameters (bank A r a b) Q ∧
      ∀ {N : ℕ → ℕ} (D : ∀ z, Circuit (N z)) {z : ℕ}, Zone A r a z →
        Ready D (time A r a z) → Window D e Q z := by
  obtain ⟨e,Q,hq,_,hh⟩ := generated_table (budget A r) 1 (fanAccuracy A r) b ha
    (MainSwap.Dense.target_pos hA r)
  refine ⟨e,Q,hq,?_⟩
  intro N D z hz hr t u
  obtain ⟨hc,hs⟩ := hh D (x:=X z) (K:=sites z) hz.ready hz.positive hz.dim hz.bound hz.dense
    (Dock.labels a (X z) (sites z)) (MainSwap.Dense.index A r z t)
    (MainSwap.Dense.order A r a b z u)
  exact ⟨hc,hs (device hz hr)⟩

theorem fixed_channel (D : ∀ z, Circuit (N z)) (ha : 0 ≤ a)
    (Q : Table A r a b) (z i : ℕ) :
    channel (freeze D (time A r a z)) ha Q z i = channel D ha Q z i := by
  have hb : body (freeze D (time A r a z)) ha Q z i = body D ha Q z i := by
    funext u
    unfold body MainSwap.Dense.code Dock.code Program.Machine.compile
    have he : freeze D (time A r a z) (key (target A r) a (X z) (sites z)) =
        D (key (target A r) a (X z) (sites z)) := freeze_at D (dim z) (time A r a z)
    rw [he]
  unfold channel
  rw [hb]

end FourierSchur.ExteriorFlow.Exchange

end
end

-- Main Swap Dense Large
section

/-! Conversion of the general dense clock to Algorithm 5.1's digital
keys. Each real precision is bounded by L cubed; no rounding up to a
larger exchange alphabet is made. -/
set_option autoImplicit false
set_option maxHeartbeats 540100
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 2300
noncomputable section
namespace FourierSchur.MainSwap.Dense
open Model EffectiveLibraryBits
open SmallEraseTM (parameters)
open PulseSlot.Variable.Physical
open Digit.Unified (growthRate growth_one Generated)
open Query.Wire (sites high low height ambient cutoff unpack_key)
open OriginalAlphabet.PulseAddress.Bank
open ExteriorFlow.Program.Machine (precision precisionFactor Oracle)
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open Direct (rawKey)
open TransformReduction (Machine)
open scoped Classical

variable {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)} {e : ℕ} {V : Machine}

def initial :=
  max (threshold 1 10 growthRate) (precisionFactor (target 1 10) growthRate)

theorem large (h : Good D 1 10 growthRate e V) (r k : ℕ) :
    Wide.Large V D r e initial k := by
  intro L hl hi u j B hj hj' hu _ hb s g _ _ _ _ hs _ _ _ F lib
  let z := rawKey L u j B
  have h₁ : 1 ≤ L := by omega
  have h₂ : 1 ≤ L^2 := Nat.one_le_pow 2 L h₁
  have h₃ : L ≤ L^2 := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) L
  have h₄ : 0 < u := lt_of_le_of_lt (Nat.zero_le _) hs

  obtain ⟨hh,hd,hk,hc⟩ := unpack_key h₂ h₄ hj'
  change height z = L^2 at hh
  change ambient z = B at hd
  change sites z = u at hk
  change cutoff z = j at hc
  have hg : ((L^2:ℕ):ℝ) ≤ growthRate*((L^2:ℕ):ℝ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) growth_one
  obtain ⟨ht,hp⟩ := max_le_iff.mp hi
  have hz : Zone 1 10 growthRate z := by
    apply zone zero_le_one le_rfl
    · rw [hh]
      exact ht.trans h₃
    · rw [hd]
      exact hj.trans_le hj'
    · rw [hh,hd]
      exact hb.trans (Real.exp_le_exp.mpr hg)
    · rw [hh,hk]
      exact hu.trans (Real.exp_le_exp.mpr ((Nat.cast_le.mpr h₃).trans hg))
    rw [hh,hk,hd]
    exact hs.le
  have hT : ExteriorFlow.Program.Machine.precision (target 1 10) growthRate (X z) ≤ L^3 := by
    change precisionFactor (target 1 10) growthRate * height z ≤ _
    rw [hh,pow_succ' L 2]
    exact Nat.mul_le_mul_right _ hp
  obtain ⟨ha,n,hn,l,hf,hr,hsq,hcap⟩ := h z hz (L^3) hT r
  unfold Query.Wire.precision at ha
  rw [hh,hk,hc,hd] at ha
  rw [hk,hh] at hn hsq
  refine ⟨Ratio.relax ha (Digit.charge 1 10 (L^2)),n,hn,l,hf,hr,hsq,?_⟩
  intro b hbl
  have hh' := (hcap b hbl).2
  rw [hk,hd,hh] at hh'
  exact hh'

theorem physical (hn : Fast N) (hd : Generation.Uniform parameters N D)
    (ho : Oracle D) (r : ℕ) :
    ∃ (V : Machine) (t K : ℕ), Generated V ∧ 2 ≤ t ∧ Wide.Physical V D r t K := by
  obtain ⟨V,e,_,hg,h⟩ := run zero_le_one 10 (a:=growthRate) le_rfl hn hd ho
  exact Wide.assemble (large h r 0) hg

end FourierSchur.MainSwap.Dense

end
end

-- Main Swap Dense Space
section

/-! An area estimate for the exchange device. A single precision is
shared by all the subrows, including the vacuum. -/
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.MainSwap.Dense.Limits
open PulseSlot.Variable.Physical.Query.Wire (sites ambient high low height)
open ExteriorFlow.Program.Machine (device precision precision_bounds groups rank alphabet key)
open ExteriorFlow.Program.DenseCost (repeatCount dense_limits direct_bounds)
open PaddedPhysical (countPower)
open OriginalAlphabet.PulseAddress.Bank.All (L d)

def Size (N : ℕ → ℕ) (P : Polynomial ℕ) :=
  ∀ b t : ℕ, 1 ≤ b → 1 ≤ t → N (Nat.pair b t) ≤ b^2 * P.eval t

theorem poly_bound (P : Polynomial ℕ) :
    ∃ e : ℕ, ∀ {t L : ℕ}, 2 ≤ L → 1 ≤ t → t ≤ L^3 → P.eval t ≤ L^e := by
  obtain ⟨c,f,h⟩ := SmallQFT.eval_power P
  refine ⟨c+3*f,?_⟩
  intro t L hL ht hu
  rw [pow_add,pow_mul]
  exact (h t ht).trans (Nat.mul_le_mul
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hL c)) (Nat.pow_le_pow_left hu f))

variable {N : ℕ → ℕ} {P : Polynomial ℕ} {A a : ℝ} {r : ℕ}

theorem packed {j w b p m K g h e f : ℕ}
    (hn : N g ≤ b^2 * P.eval h) (hP : P.eval h ≤ L w^f)
    (hL : 4 ≤ L w)
    (hm : ExteriorTint.Masked.allowance K j p b m (repeatCount (L w) countPower) +
      2*(2*m+4) ≤ K*L w^e)
    (hg : 2^j*b^2 ≤ K*L w^e) :
    ExteriorTint.Masked.workSize K j p b m (N g) ≤ K*L w^(e+f+1) := by
  have h₁ := (load_bound K j p b m (repeatCount (L w) countPower) (N g)).trans
    (Nat.add_le_add (Nat.mul_le_mul_left 2 hm) (Nat.mul_le_mul_left _
      (hn.trans (Nat.mul_le_mul_left _ hP))))
  have h₂ := Nat.mul_le_mul_right (L w^f) hg
  have h₃ : 1 ≤ L w^f := Nat.one_le_pow f _ (by omega)
  have ha := Nat.le_mul_of_pos_right (K*L w^e) h₃
  have hb := Nat.mul_le_mul_left (K*L w^e*L w^f) hL
  rw [pow_succ,pow_add]
  linarith only [h₁,h₂,ha,hb]

theorem device_fit (hA : 0 ≤ A) (r : ℕ) (a : ℝ) (h : Size N P) :
    ∃ t : ℕ, ∀ z, Zone A r a z →
      device N (target A r) a (X z) (sites z) ≤ sites z*height z^t := by
  obtain ⟨f,hf⟩ := poly_bound P
  obtain ⟨e,he⟩ := dense_limits countPower
  refine ⟨e+f+1,?_⟩
  intro z hz
  let x := X z
  let K := sites z
  let j := groups x K
  let w := ExteriorFlow.Program.Machine.rank x K
  let b := ExteriorFlow.Program.Machine.alphabet x K
  let t := ExteriorFlow.Program.Machine.precision (target A r) a x
  have hL : 240 ≤ L x := hz.large
  obtain ⟨ht,hu,_⟩ := precision_bounds (x:=x) (K:=K) hz.ready hz.power
    (target_pos hA r) hz.dim hz.bound
  obtain ⟨hd,hm,_⟩ := direct_bounds (K:=K) (d:=d x) (L:=L x) (j:=j) (w:=w)
    (c:=countPower) rfl rfl hz.dense (by omega)
  have hb := (Nat.two_pow_pos w).trans_le ((Nat.le_add_right (2^w) (2^w)).trans hd)
  obtain ⟨h₁,h₂⟩ := he (L:=L x) (K:=K) (d:=d x) (j:=j) (w:=w)
    hL hz.small rfl rfl hz.dense (32*t) (Nat.mul_le_mul_left _ hu)
  dsimp only [device,ExteriorFlow.Program.Machine.key,ExteriorFlow.Program.Machine.alphabet]
  have ans := packed (P:=P) (j:=j) (w:=x) (p:=w) (h b t hb ht)
    (hf (by omega) ht hu) (by omega) h₁
    ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right (2^j) hm)).trans h₂)
  dsimp only [x,K,j,w,b,t,ExteriorFlow.Program.Machine.alphabet,height,X] at ans ⊢
  with_reducible_and_instances exact ans

end FourierSchur.MainSwap.Dense.Limits

end
end

-- Exterior Flow Fixed Program
section

/-! The same binary family works for any installed exchange.  Action
and fees at a request only use its single precision level. -/
set_option autoImplicit false
set_option maxHeartbeats 177000
set_option maxRecDepth 9800
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 2300
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange
open Model (Circuit dagger)
open Model.Generation (Uniform)
open SmallEraseTM (parameters)
open EffectiveLibraryBits (Fast)
open QueryPhysical (Billed squares)
open PulseSlot.Variable.Physical.Query.Wire (sites ambient height cutoff budget nativeWorks)
open PulseSlot.Variable.Physical.Digit.Unified (Generated)
open MainSwap.Dense (X target Zone Window Table bank channel body cap fee envelope
  output output_generated works channels)
open HaarFinalParam (power degree)
open PaddedPhysical (countPower)
open Program.Machine (precision alphabet key generated_table alphabet_min)
open ExteriorJoin (SwapAction)
variable {A a : ℝ} {r z t k n g : ℕ} {b : Bool} {c c' : ℝ}
    {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)} {S : Circuit n}

/-- Each charged block is the exchange of the indicated dimension at
exactly level t or its adjoint. The per-call accuracy includes workspace. -/
def Charged (D : ∀ z, Circuit (N z)) (t g : ℕ) (c : ℝ) {n : ℕ} (S : Circuit n) :=
  ∃ f ≤ g, ∃ l : List ℕ, squares l ≤ g ∧
    Billed (fixed D t) S f l ∧ Billed (fixed D t) (dagger S) f l ∧
    ∀ b ∈ l, 2 ≤ b ∧ (b:ℝ) ≤ c ∧
      SwapAction (D (Nat.pair b t)) (32*t) (b^2) b (Real.exp (-(t:ℝ)))

theorem Charged.weaken (h : Charged D t g c S) (hg : g ≤ k) (hc : c ≤ c') :
    Charged D t k c' S := by
  obtain ⟨f,hf,l,hl,h₁,h₂,h₃⟩ := h
  refine ⟨f,hf.trans hg,l,hl.trans hg,h₁,h₂,?_⟩
  intro b hb
  obtain ⟨hs,hb',hu⟩ := h₃ b hb
  exact ⟨hs,hb'.trans hc,hu⟩

theorem Charged.ordinary (hg : S.length ≤ g) : Charged D t g c S := by
  refine ⟨_,hg,[],Nat.zero_le _,.gates S,?_,by simp⟩
  simpa only [Model.dagger_cost] using Billed.gates (lib:=fixed D t) (dagger S)

def limit (K M L e : ℕ) := max 1 ((K:ℝ)/M)*((L^e:ℕ):ℝ)

theorem tighten (hr : Ready D t)
    (h : MainSwap.Native.Receipt (freeze D t) t 0 (cap z k) g S) :
    Charged D t g (limit (sites z) (ambient z) (height z) k) S := by
  obtain ⟨f,hf,cs,hc,ha,hb,_⟩ := h
  obtain ⟨l,hl,hs,hb'⟩ := exact_script hb
  have hd : ∀ b ∈ l, b = dim z := fun b h => (ha b (hs b h)).1
  have he : l.reverse = l := by
    have h₀ := List.eq_replicate_length.mpr hd
    exact (congrArg List.reverse h₀).trans ((List.reverse_replicate ..).trans h₀.symm)
  have hr' := reverse hb'
  rw [he] at hr'
  refine ⟨f,hf,l,hl.trans hc,hb',hr',?_⟩
  intro b h
  have hp : 2 ≤ b := (alphabet_min (X z) (sites z)).trans_eq (hd b h).symm
  exact ⟨hp,(ha b (hs b h)).2,hr b hp (guarantees hb' b h).2⟩

def Serves (D : ∀ z, Circuit (N z)) (A : ℝ) (r : ℕ) (a : ℝ) (e : ℕ)
    (V : ℕ → Σ n, Circuit n) :=
  ∀ z, Zone A r a z → Ready D (time A r a z) →
    nativeWorks (V z).2 (PulseSlot.Variable.Physical.Query.Wire.precision A r z)
      (sites z) (cutoff z) (ambient z) (Real.exp (-(budget A r)*height z)) ∧
    Charged D (time A r a z) (sites z*height z^e) (limit (sites z) (ambient z) (height z) e)
      (V z).2

theorem series (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    ∃ t : ℕ, ∀ {N : ℕ → ℕ} (D : ∀ z, Circuit (N z)), Fast N → Uniform parameters N D →
      ∃ V : ℕ → Σ n, Circuit n, Generated V ∧ Serves D A r a t V := by
  choose E Q hq hh using fun b => window hA r b ha
  have ha' : 0 ≤ a := (Nat.cast_nonneg _).trans ha
  let e := envelope A r a E
  let t := max (e + 8) (degree countPower+1)
  have ht : degree countPower+1 ≤ t := le_max_right ..
  refine ⟨t,?_⟩
  intro N D hn hd
  refine ⟨output D hA ha' Q,output_generated hA ha' hq hn hd,?_⟩
  intro z hz hr
  dsimp only [output]
  let T := time A r a z
  have hm := works (E:=E) (Q:=Q) (fun b => hh b D hz hr) hz
  have hi : ∀ b (j : Fin (PulseSlot.Variable.Physical.Query.Wire.supplyBits A r z+2)),
      MainSwap.Native.Account (freeze D T) T 0 (cap z t) (sites z*height z^e)
        (channels D ha' Q b z j.val) := by
    intro b j
    change MainSwap.Native.Account _ _ _ _ _ (channel D ha' (Q b) z j.val)
    rw [← fixed_channel]
    refine ((hh b (freeze D T) hz (ready_freeze hr)).channel_bill hz le_rfl ht j.val).mono ?_
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right ((show 1 ≤ 240 by decide).trans hz.large)
    cases b
    · exact le_max_right ..
    exact le_max_left ..
  obtain ⟨hact,hrec⟩ := MainSwap.Native.paid hA hz.full hz.large hz.power hz.size hz.dim hm hi
  have hg : sites z*height z^(e+8) ≤ sites z*height z^t :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ((show 1 ≤ 240 by decide).trans hz.large)
      (le_max_left ..))
  exact ⟨hact,(tighten hr hrec).weaken hg le_rfl⟩

end FourierSchur.ExteriorFlow.Exchange

end
end

-- Main Swap Dense Tree
section

/-! I.2. Eliminate the digital pulse supply from the recursive gate
count. The gate error, both directions and the dimension invoice are
attached to the very same circuit. The generated pulse family and
the tree program are included in the witness. -/
set_option autoImplicit false
set_option maxHeartbeats 540100
set_option maxRecDepth 8200
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3100
noncomputable section
namespace FourierSchur.MainSwap
open Model EffectiveLibraryBits
open SmallEraseTM (parameters)
open PulseSlot.Variable.Physical.Digit.Unified (Generated)
open Recursion (weight)
open ExteriorFlow.Program.Machine (oracle_of_whole)
open FourierSchur.Uniform (Instance)
open TransformReduction (Machine)
open RowCircuitGenerator (valid)
open scoped Classical

variable {p : ℝ}

def Program (p : ℝ) (cost : ℕ → ℕ → ℝ) :=
  ∃ (C : ℝ) (d : ℕ) (w : ℕ → ℕ) (D : ∀ z, Circuit (w z)),
    0 < C ∧ Fast w ∧ (∀ z, 1 ≤ w z) ∧ Generation.Uniform parameters w D ∧
    Generation.Uniform parameters w (fun z => dagger (D z)) ∧ Whole p C d D ∧
    ∃ (V : Machine) (t K H e : ℕ) (T : Machine) (J c : ℝ),
      Generated V ∧ 2 ≤ t ∧ Wide.Physical V D 0 t K ∧
      0 < J ∧ 0 < c ∧ Wide.Layer V T t H e ∧ Direct.Public H ∧
      Fast (fun q => (T q).1) ∧ (∀ q, (T q).1 = Wide.room V e q) ∧
      ∀ x : Instance, valid x → Direct.Fourier D H 0 e cost J c x

theorem recursive_gates (hp : 2 ≤ p) (hyp : Hypothesis p) : Program p (weight (p-2)) := by
  obtain ⟨C,d,w,D,hC,hw,hw₁,hd,hd',whole⟩ := positive_book hp hyp
  obtain ⟨V,t,K,hg,ht,hp₀⟩ := Dense.physical hw hd (oracle_of_whole whole) 0
  obtain ⟨H,e,T,J,c,hJ,hc,layer,public₀,fast,room,h⟩ := Wide.run hp hp₀ hC whole ht
  exact ⟨C,d,w,D,hC,hw,hw₁,hd,hd',whole,V,t,K,H,e,T,J,c,hg,ht,hp₀,hJ,hc,
    layer,public₀,fast hg.1,room,h⟩

theorem quadratic_gates (hyp : Hypothesis 2) : Program 2 (fun n _ => (n:ℝ)) := by
  have h := recursive_gates le_rfl hyp
  have e : weight ((2:ℝ)-2) = (fun n _ : ℕ => (n:ℝ)) := by
    funext n m
    simp [weight]
  rw [e] at h
  exact h

end FourierSchur.MainSwap

end
end

-- Main Swap Wide Generated
section

/-! The swap family, digital pulse instances, materialized controlled
layers and their row-extension wrappers all have uniform printers. -/
set_option autoImplicit false
set_option maxHeartbeats 540100
set_option maxRecDepth 7600
noncomputable section
namespace FourierSchur.MainSwap
open Model EffectiveLibraryBits
open SmallEraseTM (parameters)
open Recursion (weight)
open ExteriorFlow.Program.Machine (oracle_of_whole)
open FourierSchur.Uniform (Instance)
open TransformReduction (Machine)
open RowCircuitGenerator (valid)
open InteractionLayerNext (Printed)
open MainPhysical (interpret)
open RegisterLoading.Device (loader normal printed)

variable {p : ℝ}

def Materialized (p : ℝ) (cost : ℕ → ℕ → ℝ) :=
  ∃ (C : ℝ) (d : ℕ) (w : ℕ → ℕ) (D : ∀ z, Circuit (w z)),
    0 < C ∧ Fast w ∧ (∀ z, 1 ≤ w z) ∧ Generation.Uniform parameters w D ∧
    Generation.Uniform parameters w (fun z => dagger (D z)) ∧ Whole p C d D ∧
    ∃ (V T : Machine) (t K H e : ℕ) (J c : ℝ),
      0 < J ∧ 0 < c ∧ Printed V ∧ 2 ≤ t ∧ Wide.Physical V D 0 t K ∧
      Printed T ∧ Printed (InteractionLayerNext.Rows.dynamic T) ∧
      Wide.Layer V (interpret T) (max 10 (max t 40)) H e ∧ Direct.Public H ∧ RawCalls.Sheets T H ∧
      (∀ q, (interpret T q).1 = (T q).1 ∧ (interpret T q).2.length = (T q).2.length) ∧
      ∀ x : Instance, valid x → Wide.Exposed V T D H 0 e cost J c x

theorem direct_program (hp : 2 ≤ p) (hyp : Hypothesis p) : Materialized p (weight (p-2)) := by
  obtain ⟨C,d,w,D,hC,hw,hw₁,hd,hd',whole⟩ := positive_book hp hyp
  obtain ⟨V,t,K,hg,ht,hp₀⟩ := Dense.physical hw hd (oracle_of_whole whole) 0
  obtain ⟨T,H,e,J,c,hJ,hc,pt,pr,layer,prog,raw,ok⟩ :=
    Wide.ordered_tree hp hC whole hg hp₀ (printed 1) normal
  exact ⟨C,d,w,D,hC,hw,hw₁,hd,hd',whole,V,T,t,K,H,e,J,c,
    hJ,hc,hg,ht,hp₀,pt,pr,layer,prog,RawCalls.sheets pt H,raw,fun x hx => Wide.expose (ok x hx)⟩

theorem quadratic_program (hyp : Hypothesis 2) :
    Materialized 2 (fun n _ => (n:ℝ)) := by
  have h := direct_program le_rfl hyp
  have e : weight ((2:ℝ)-2) = (fun n _ : ℕ => (n:ℝ)) := by
    funext n m
    simp [weight]
  rw [e] at h
  exact h

end FourierSchur.MainSwap

end
end

-- Main Swap Dense Room
section

/-! Bound all work registers of a single digital call, including the
design seed, the clock, two mask registers, and the padding tray. -/
set_option autoImplicit false
set_option maxHeartbeats 162000
set_option maxRecDepth 8000
noncomputable section
namespace FourierSchur.MainSwap.Dense.Limits
open PulseSlot.Variable PulseSlot.Variable.Physical
open Query.Wire (sites high low height ambient budget fanAccuracy sites_pos)
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet (designCoefficient)
open ExteriorFlow
open ExteriorFlow.Program.Machine (device precision precision_bounds)
open PaddedPhysical (countPower)
variable {A a : ℝ} {r z e : ℕ} {b : Bool}
    {N : ℕ → ℕ} {P : Polynomial ℕ}

theorem plus {L K i j m n : ℕ} (hL : 2 ≤ L) (hi : i ≤ K*L^m) (hj : j ≤ K*L^n) :
    i+j ≤ K*L^(max m n+1) :=
  (Nat.add_le_add hi hj).trans (add_rates hL le_rfl le_rfl)

attribute [local irreducible] All.L All.d
theorem frame_cost (hz : Zone A r a z) :
    Masked.total (sites z) (high z) (Query.Wire.low z) +
      Prepare.effort (high z+Query.Wire.low z) (passes a z) +
      Packet.extent (sites z) (high z) (Query.Wire.low z) ≤ sites z*height z^((Packet.seedFee a).natDegree+1) := by
  let K := sites z
  let L := height z
  have hk : 1 ≤ K := sites_pos z
  have he : HaarFinalParam.bits L countPower (ambient z) = high z + Query.Wire.low z :=
    Dock.split_bits (X z) (sites z)
  have hs : Prepare.seed (high z+Query.Wire.low z) (passes a z) ≤ (Vacua.Print.seedRule a).eval L := by
    rw [← he]
    exact Vacua.Print.seed_budget hz.large hz.power hz.dim
  have h₀ := he.symm.trans_le (Vacua.Print.word_bound hz.large hz.power hz.dim)
  have hn := hs.trans (Nat.le_mul_of_pos_left _ hk)
  apply le_trans _ (Nat.mul_le_mul_left _ hz.seed_fee)
  rw [Packet.seedFee_eval]
  change ((K+K)*(high z+Query.Wire.low z+2)+(K+K)*1) +
    (Prepare.seed (high z+Query.Wire.low z) (passes a z)+Prepare.seed (high z+Query.Wire.low z) (passes a z)) +
    ((K+K)*(high z+Query.Wire.low z+2)+1) ≤ K*(94*(Vacua.Print.seedRule a).eval L +
      24*(designCoefficient a*L+2)+12)
  linarith only [hk,hn,Nat.mul_le_mul_left K h₀,
    Nat.zero_le (K*(Vacua.Print.seedRule a).eval L),Nat.zero_le (K*(designCoefficient a*L))]

def stage (A : ℝ) (r : ℕ) (a : ℝ) (b : Bool) :=
  Program.bankExponent (budget A r) 1 (fanAccuracy A r) (target A r) a b

theorem head_bound (hA : 0 ≤ A) (hz : Zone A r a z) (b : Bool) :
    Dock.head (budget A r) 1 (fanAccuracy A r) (target A r) a b (X z) ≤
      sites z*height z^(max (stage A r a b) 4+1) := by
  have hL : 240 ≤ height z := hz.large
  have hk : 1 ≤ sites z := sites_pos z
  have hp := (precision_bounds (x:=X z) (K:=sites z) hz.ready hz.power
    (target_pos hA r) hz.dim hz.bound).2.1
  have hb := Program.bank_bound (x:=X z) (budget A r) 1 (fanAccuracy A r) (target A r) a b hL hk
  apply plus (by omega)
  · exact (All.width_bound _ _ _ _ _ _ hz.large hz.positive).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans hb)
  · apply le_trans _ (Nat.le_mul_of_pos_left _ hk)
    rw [show (4:ℕ) = 3+1 from rfl,pow_succ']
    have ha : 1 ≤ height z^3 := Nat.one_le_pow _ _ (by omega)
    have he := Nat.mul_le_mul_right (height z^3) hL
    change ExteriorFlow.Program.Machine.precision (target A r) a (X z) ≤ height z^3 at hp
    omega

def side (A : ℝ) (r : ℕ) (a : ℝ) (e : ℕ) (b : Bool) :=
  max ((Packet.seedFee a).natDegree+1) (max 16 (max (max (stage A r a b) 4+1) e+1)+1)+1

theorem side_cost (hA : 0 ≤ A) (hz : Zone A r a z) (b : Bool)
    (hs : device N (target A r) a (X z) (sites z) ≤ sites z*height z^e) :
    work N A r a b z ≤ sites z*height z^side A r a e b := by
  have hL : 2 ≤ height z := (by decide : 2 ≤ 240).trans hz.large
  have hh := plus hL (head_bound hA hz b) hs
  have hv := Dock.vacuum_fee (x:=X z) (K:=sites z) (B:=target A r) (a:=a)
    hz.large hz.dense hz.small hz.vacuum
  have hu := plus hL (frame_cost hz) (plus hL ((Nat.le_add_right _ _).trans hv) hh)
  unfold work Packet.space room Dock.spare
  apply le_trans _ hu
  have regroup (i j k l : ℕ) : i + (j + k) + l ≤ i + j + l + k := by omega
  exact regroup ..

theorem span_cost (hA : 0 ≤ A) (r : ℕ) (a : ℝ) (h : Size N P) :
    ∃ v : ℕ, ∀ z, Zone A r a z →
      Native.span A r (work N A r a) z ≤ sites z*height z^v := by
  obtain ⟨e,he⟩ := device_fit hA r a h
  let t := max (side A r a e false) (side A r a e true)
  refine ⟨t+8,?_⟩
  intro z hz
  apply (Native.public_bounds hA hz.full hz.large hz.power hz.size hz.dim t).2
  intro b
  refine (side_cost hA hz b (he z hz)).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right ((show 1 ≤ 240 by decide).trans hz.large) ?_))
  cases b
  · exact le_max_left ..
  · exact le_max_right ..

end FourierSchur.MainSwap.Dense.Limits

end
end

-- Exterior Flow Fixed Length
section

/-! Literal circuit lengths for both directions, with no control
overhead on the exchange sublists. -/
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange
open Model (Circuit dagger dagger_cost)
open QueryPhysical (Billed squares)
open PulseSlot.Visit (Block)
open Control (place_length)
open PulseRoutePlace (relabel_length)
open ExteriorJoin (SwapAction)
variable {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}
    {m n b t g e : ℕ} {c : ℝ} {S : Circuit n} {F : Circuit m} {l : List ℕ}

theorem block_size (h : Block F S e) (he : e = 0) : S.length = F.length := by
  induction h with
  | base => rfl
  | embed E _ ih => rw [place_length]; exact ih he
  | rename E _ ih => rw [relabel_length]; exact ih he
  | guard => contradiction

theorem cell_size (h : fixed D t n b S) : S.length = (D (Nat.pair b t)).length := by
  rcases h.2.2.2 with h|h
  · exact block_size h rfl
  exact (block_size h rfl).trans (dagger_cost _)

def listed (D : ∀ z, Circuit (N z)) (t : ℕ) (l : List ℕ) :=
  (l.map (fun b => (D (Nat.pair b t)).length)).sum

theorem measured (h : Billed (fixed D t) S g l) : S.length = g + listed D t l := by
  induction h with
  | gates F => simp [listed]
  | call h => simpa [listed] using cell_size h
  | seq _ _ hi hj =>
    rw [List.length_append,hi,hj]
    simp only [listed,List.map_append,List.sum_append]
    omega

def Manifest (D : ∀ z, Circuit (N z)) (t g : ℕ) (c : ℝ) {n : ℕ} (S : Circuit n) :=
  ∃ f ≤ g, ∃ l : List ℕ, squares l ≤ g ∧
    Billed (fixed D t) S f l ∧ Billed (fixed D t) (dagger S) f l ∧
    S.length = f + listed D t l ∧ (dagger S).length = f + listed D t l ∧
    ∀ b ∈ l, 2 ≤ b ∧ (b:ℝ) ≤ c ∧
      SwapAction (D (Nat.pair b t)) (32*t) (b^2) b (Real.exp (-(t:ℝ)))

theorem Charged.manifest (h : Charged D t g c S) : Manifest D t g c S := by
  obtain ⟨f,hf,l,hl,h₀,h₁,hc⟩ := h
  exact ⟨f,hf,l,hl,h₀,h₁,measured h₀,measured h₁,hc⟩

end FourierSchur.ExteriorFlow.Exchange

end
end
