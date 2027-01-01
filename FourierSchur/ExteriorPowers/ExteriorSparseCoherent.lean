import FourierSchur.ExteriorPowers.ExteriorSparseApply
import FourierSchur.QueryCircuits.QueryKeyCost
import FourierSchur.CircuitAssembly.Constant
import FourierSchur.MatrixMultiplication.Device
import FourierSchur.CollectiveSwaps.WideBranches
import FourierSchur.ExteriorPowers.ExteriorFlowOrbitCharge
import FourierSchur.CollectiveSwaps.WideOutput
import FourierSchur.MainResults.PhysicalImplementation

-- Exterior Sparse Coherent
section

/-! Coherent local action on the direct sum of all live columns of
one sparse directory position. Both the unused row contents and the
active group can vary from column to column. The exchange circuit is
placed once. The error is charged to the full input norm. -/
set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 6650
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1700
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open Model Control
open ShuffleLift (slot slot_run)
open ExteriorHaar (W route routing rawGroups standardHamilton)
open ExteriorTint.Local (Fiber route_norm)
open ExteriorFlow (phase Choice install install_data)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorDual (reverse_distance)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {p k l K m L t w b : ℕ} {M ε : ℝ}

abbrev liveSize (m K p t b w : ℕ) := ExteriorDual.Sparse.span m K p (headBits t (b*b)+w)

def placed (K p : ℕ) (i : Fin m) (hN : nativeWidth t (b*b) b ≤ w+1) (hb : 1+1 ≤ b)
    (dual : Bool) (U : Circuit (w+1)) :=
  place (flat (liveSize m K p t b w) (witnessWidth K p m)) (advance K p i hN hb dual U)

theorem placed_trace (K p : ℕ) (i : Fin m) (hN : nativeWidth t (b*b) b ≤ w+1) (hb : 1+1 ≤ b)
    (dual : Bool) (U : Circuit (w+1)) :
    DigitalPulse.Edge.Guard.Trace U (placed K p i hN hb dual U) b :=
  .atWires _ (advance_trace K p i hN hb dual U)

variable (cL : PulseSlot.Variable.Frame p 0 K k) (cR : PulseSlot.Variable.Frame p 0 K l)
    (v : Choice) (i : Fin m) (d : Bool) (y : ℝ) (U : Circuit (w+1))
    (hN : nativeWidth t (b*b) b ≤ w+1) (hb : 1+1 ≤ b)
    (X : Column p k l v → Fin m → Bits (headBits t (b*b)+w))

def lane (x : W k l (2^p) 1) (next : Bool) (z : Live cL cR v i) :
    Space (liveSize m K p t b w) :=
  let G := Classical.choose z.property
  let Y := rawGroups k l 1 d v G y x
  let Z := phase (standardHamilton k l 1 d v.1 v.2.1 z.val.1) (-y) Y
  resident (localFrames z.val.2 (Classical.choose_spec z.property)) i (X z.val) hN hb y
    (Fiber.read z.val.2 (if next then Z else Y))

def subtotal (x : W k l (2^p) 1) (next : Bool) :=
  ∑ z, slot (flat _ _) (witnessWord cL cR v i z) (lane cL cR v i d y hN hb X x next z)

theorem live_expense (x : W k l (2^p) 1) :
    let C := placed K p i hN hb (v.1 && d) U
    let S := subtotal cL cR v i d y hN hb X x
    ‖run C (S false) - S true‖^2 =
      ∑ z : Column p k l v, expense cL cR v i d y U hN hb (X z) x z.2 := by
  intro C S
  let A := advance K p i hN hb (v.1 && d) U
  let F := lane cL cR v i d y hN hb X x
  let E := flat (liveSize m K p t b w) (witnessWidth K p m)
  let D := fun z => run A (F false z) - F true z
  have he : run C (S false) - S true = ∑ z, slot E (witnessWord cL cR v i z) (D z) := by
    simp only [S,subtotal,C,placed,map_sum,slot_run,D,A,E,F,map_sub,Finset.sum_sub_distrib]
  rw [he,HodgeLift.norm_sq E _ (witness_injective cL cR v i)]
  refine Fintype.sum_of_injective (fun z : Live cL cR v i => z.val) Subtype.val_injective _ _ ?_ ?_
  · intro z hz
    exact dif_neg (fun h => hz ⟨⟨z,h⟩,rfl⟩)
  intro z
  rw [expense,dif_pos z.property]
  dsimp only
  rw [reverse_distance,max_self]
  rfl

theorem live_action {x : W k l (2^p) 1} {hg : ∃ s : ℕ, 2^p = 2^s}
    (hu : SwapAction U t (b*b) b ε) (hε : 0 ≤ ε) (hy : |y| ≤ 1)
    (hL : 0 < L) (hM : 0 ≤ M) (hMb : M ≤ b) (hx : Supported m x)
    (hP : (install k l 1 hg d v).bad (install_data v d) L b M x = 0) :
    let C := placed K p i hN hb (v.1 && d) U
    let R := route k l (routing 1 hg d v) x
    let S := subtotal cL cR v i d y hN hb X R
    ‖run C (S false) - S true‖ ≤ tariff t (b*b) b ε * ‖x‖ ∧
      ‖run (dagger C) (S true) - S false‖ ≤ tariff t (b*b) b ε * ‖x‖ := by
  intro C R S
  rw [reverse_distance,and_self]
  apply le_of_sq_le_sq _ (by unfold tariff; positivity)
  erw [live_expense cL cR v i d y U hN hb X R,Fintype.sum_sigma]
  have hm := score_total cL cR v i d y R (hx.route (routing 1 hg d v))
  have hR : ‖R‖ = ‖x‖ := route_norm _ _
  rw [mul_pow,← hR]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun z _ =>
    expense_bound cL cR v i d y U hN hb (X ⟨a,z⟩) hu hy hL hM hMb hP z

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Main Install Discharge
section

/-! Instantiate the polynomial once for all substitutions. The base case
uses the generated root family, and the recursive step prices only children
of strictly smaller size with their generated precisions. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8200
noncomputable section
namespace FourierSchur.MainInstall.Family
open Model QueryPhysical OriginalAlphabet Recursion EffectiveLibraryBits
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open PulseSlot.Variable.Physical.Digit.Unified (Supplied poolWith growthRate Range Receipt callsAt)
open SmallUniform (pvParameter psRoot)
open SchurSlice (W)
open MainTensor (Shears allowance compression binarySegment)
open Ticket (Paid Tariff stepSize Local purse)
open Recursive (Narrow)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {p : ℝ} {F : Shears (2+p)} {D : MainCount.Driver}
variable {m w d L b : ℕ} {P R G Q : Polynomial ℕ}

def tariffPoly (G Q : Polynomial ℕ) := purse G (SparseFees.fanPrice 1 10 growthRate) Q

theorem tariffPoly_lower (G Q : Polynomial ℕ) (L : ℕ) :
    2 ≤ (tariffPoly G Q).eval L ∧
    Ticket.factor (2*G.eval L) ((SparseFees.fanPrice 1 10 growthRate).eval L) (Q.eval L) ≤
      (tariffPoly G Q).eval L := by
  rw [tariffPoly,Ticket.purse_eval]
  exact ⟨Nat.le_add_right ..,Nat.le_add_left ..⟩

def Settled (F : Shears (2+p)) (D : MainCount.Driver)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (R G : Polynomial ℕ) (m w b L : ℕ) : Prop :=
  ∃ (s : Source) (V : ℕ → Σ n, Circuit n),
    Ticket.Installed s F D U (stepSize p m w b) R ∧ FastWidth s ∧ Fits s ∧
    Supplied (e:=s) 1 10 growthRate V G ∧
    ∀ {K j d : ℕ}, Range 1 10 growthRate L m d → 0 < K → K ≤ m → j ≤ d →
      K ≤ d*w → K ≤ 3*d^2 →
      let z := request L K d j
      let v := V z
      let l := callsAt 1 10 growthRate z
      Receipt (poolWith (engine:=s) 1 10 growthRate m d L) v 1 10 growthRate L K j d G ∧
      v.1 ≤ K*G.eval L ∧
      ∃ g ≤ K*G.eval L, ∃ ys, Paid s F D U (stepSize p m w b) 1 10 growthRate m d L v.2 g l ys ∧
        (v.2.length:ℝ) ≤ allowance p b m w ∧ ((dagger v.2).length:ℝ) ≤ allowance p b m w

theorem Standard.settle (h : Standard F D P R G) (hq : Tariff F D 1 10 growthRate Q)
    (hu : Narrow U P) (hp : 0 < p) (hm : 2 ≤ m) (hw : 1 ≤ w)
    (hb : (tariffPoly G Q).eval L ≤ b) (hc : Local p U m w b L) :
    Settled F D U R G m w b L := by
  obtain ⟨s,V,hi,hf,ht,hv⟩ := h hu (S:=stepSize p m w b) (fast_const _)
  refine ⟨s,V,hi,hf,ht,hv,?_⟩
  intro K j d hL hk hk' hj hk₁ hk₂ z v l
  have hv' := hv.2 m d L hL K j hk hk' hj
  refine ⟨hv',hv'.2.1,?_⟩
  obtain ⟨_,_,⟨g,hg,hpaid,_⟩,hs,hr⟩ := hv'
  obtain ⟨ys,hy⟩ := Ticket.charge hi zero_le_one le_rfl hpaid.extend
  change squares l ≤ K*G.eval L at hs
  unfold squares at hs
  have hgood : RecursionNode.Good m w (G.eval L) ⟨K,d,l,g⟩ :=
    chunk_ok (l:=l) hL.2.1 hk' hk₁ hk₂ hs hg hr
  have hcap : K*G.eval L ≤ m*(2*G.eval L) :=
    Nat.mul_le_mul hk' (Nat.le_mul_of_pos_left _ (by decide))
  have hbound : ∀ a ∈ l, (a:ℝ) ≤ radius m w * ((2*G.eval L:ℕ):ℝ) := by
    intro a hmem
    have he : max 1 ((K:ℝ)/d) ≤ 2*radius m w :=
      RecursionNode.scale_radius (by omega) hw hgood
    refine (hr a hmem).trans ((mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans_eq ?_)
    push_cast
    ring
  obtain ⟨h₂,hh⟩ := tariffPoly_lower G Q L
  exact ⟨g,hg,ys,hy,hy.contract hp hm hw (h₂.trans hb) hq (hh.trans hb)
    (hg.trans hcap) (hs.trans hcap) hbound hc⟩

theorem installed_level (hτ : Rank.omega < 2+p) :
    ∃ (F : Shears (2+p)) (D : MainCount.Driver) (P R G A : Polynomial ℕ),
      F.Compact D ∧ Narrow psRoot P ∧ Standard F D P R G ∧
      ∀ {m w b L : ℕ}, 2 ≤ m → 1 ≤ w → A.eval L ≤ b →
        binarySegment m w (compression p b) < m ∧
        (min (w^2) m ≤ compression p b → Settled F D psRoot R G m w b L) ∧
        ∀ {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)},
          Narrow U P → Local p U m w b L → Settled F D U R G m w b L := by
  have hp : 0 < p := by linarith [Rank.two_le_omega]
  obtain ⟨F,D,P,R,G,Q,hF,hP,h,hQ⟩ := standard_seed hτ
  refine ⟨F,D,P,R,G,tariffPoly G Q,hF,hP,h,?_⟩
  intro m w b L hm hw hb
  exact ⟨Ticket.clip hp ((tariffPoly_lower G Q L).1.trans hb) hm,
    fun hs => h.settle hQ hP hp hm hw hb (Local.base hs),
    fun hu hc => h.settle hQ hu hp hm hw hb hc⟩

end FourierSchur.MainInstall.Family

end
end

-- Main Install Levels
section

/-! One binary slot printer works simultaneously for all levels. On a
level its segment size and tariff are computed from the level stored
in the actual fan key, including on each occurrence in a mixed bill. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800
noncomputable section
namespace FourierSchur.MainInstall.Family
open Model QueryPhysical EffectiveLibraryBits OriginalAlphabet Recursion
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open PulseSlot.Variable.Physical.Digit.Unified (Supplied poolWith growthRate)
open SmallUniform (pvParameter psRoot polynomial_fast)
open SchurSlice (W)
open Fan.Request (level level_fast)
open MainTensor (Shears binarySegment compression compression_fast allowance)
open Ticket (Tariff Paid Local)
open Recursive (Narrow)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {p : ℝ} {F : Shears (2+p)} {D : MainCount.Driver}
variable {P R G Q : Polynomial ℕ} {m w : ℕ → ℕ}

def levels (p : ℝ) (m w : ℕ → ℕ) (A : Polynomial ℕ) (z : ℕ) :=
  binarySegment (m (OriginalAlphabet.Fan.Request.level z)) (w (OriginalAlphabet.Fan.Request.level z)) (compression p (A.eval (OriginalAlphabet.Fan.Request.level z)))

theorem levels_fast (p : ℝ) (hm : Fast m) (hw : Fast w) (A : Polynomial ℕ) :
    Fast (levels p m w A) :=
  compression_fast p (hm.comp OriginalAlphabet.Fan.Request.level_fast) (hw.comp OriginalAlphabet.Fan.Request.level_fast) ((polynomial_fast A).comp OriginalAlphabet.Fan.Request.level_fast)

def PrintedLevels (F : Shears (2+p)) (D : MainCount.Driver)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (R G A : Polynomial ℕ) (m w : ℕ → ℕ) : Prop :=
  ∃ (s : Source) (V : ℕ → Σ n, Circuit n),
    Ticket.Installed s F D U (levels p m w A) R ∧ FastWidth s ∧ Fits s ∧
    Supplied (e:=s) 1 10 growthRate V G ∧
    ∀ {M d L g n : ℕ} {C : Circuit n} {l : List ℕ},
      Billed (Extended (poolWith (engine:=s) 1 10 growthRate M d L)) C g l →
      ∃ ys, Paid s F D U (levels p m w A) 1 10 growthRate M d L C g l ys ∧
      ∀ {calls : List ℕ}, 2 ≤ m L → 1 ≤ w L →
        (∀ i ∈ calls, 2 ≤ i) → 2*calls.sum ≤ m L →
        g ≤ m L*(2*G.eval L) → squares l ≤ m L*(2*G.eval L) →
        (∀ a ∈ l, (a:ℝ) ≤ radius (m L) (w L) * ((2*G.eval L:ℕ):ℝ)) →
        Local p U (m L) (w L) (A.eval L) L →
        let f := allowance p (A.eval L)
        let bill := RecursionNode.invoice f (calls.map (fun i => (i,min (w L) i)))
        (C.length:ℝ) + bill ≤ f (m L) (w L) ∧ ((dagger C).length:ℝ) + bill ≤ f (m L) (w L)

theorem Standard.levels (h : Standard F D P R G) (hq : Tariff F D 1 10 growthRate Q)
    (hu : Narrow U P) (hp : 0 < p) (hm : Fast m) (hw : Fast w) :
    PrintedLevels F D U R G (tariffPoly G Q) m w := by
  obtain ⟨s,V,hi,hf,ht,hv⟩ := h hu (levels_fast p hm hw (tariffPoly G Q))
  refine ⟨s,V,hi,hf,ht,hv,?_⟩
  intro M d L g n C l hc
  obtain ⟨ys,hy⟩ := Ticket.charge hi zero_le_one le_rfl hc
  refine ⟨ys,hy,?_⟩
  intro calls hm₀ hw₀ hc₀ hh hg hs hr hu₀
  obtain ⟨hb,he⟩ := tariffPoly_lower G Q L
  exact hy.total hp hm₀ hw₀ hb hq he hg hs hr hu₀
    (fun y hmem => by rw [Family.levels,hy.level y hmem]) hc₀ hh

theorem all_levels (hτ : Rank.omega < 2+p) :
    ∃ (F : Shears (2+p)) (D : MainCount.Driver) (P R G A : Polynomial ℕ),
      F.Compact D ∧ Narrow psRoot P ∧
      ∀ {m w : ℕ → ℕ}, Fast m → Fast w →
        PrintedLevels F D psRoot R G A m w ∧
        ∀ {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)},
          Narrow U P → PrintedLevels F D U R G A m w := by
  have hp : 0 < p := by linarith [Rank.two_le_omega]
  obtain ⟨F,D,P,R,G,Q,hF,hP,h,hQ⟩ := standard_seed hτ
  exact ⟨F,D,P,R,G,tariffPoly G Q,hF,hP,
    fun hm hw => ⟨h.levels hQ hP hp hm hw,fun hu => h.levels hQ hu hp hm hw⟩⟩

end FourierSchur.MainInstall.Family

end
end

-- Exterior Flow Spin Axis
section

/-! Binary segmentation for square swap requests. Every fan call
retains the ambient dimension and level of the parent slot. -/
set_option autoImplicit false
set_option maxHeartbeats 1980000
set_option maxRecDepth 7500
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Orbit
open Model (Circuit)
open MainInstall (Source)
open MainInstall.Ticket (Local Paid all_active index_digits rescale rescale_eval)
open MainInstall.Recursive (Narrow Rate)
open MainTensor (Shears binarySegment compression allowance compression_fast ratePower)
open PulseSlot.Variable.Physical.Query.Wire (fan fanAccuracy fan_dim)
open PulseSlot.Variable.Physical.Digit.Unified (growthRate)
open OriginalAlphabet.Fan.Request (dim level level_fast input_fast)
open PulseSlot.Variable.Physical.Vacua.Print (registerRule)
open SmallUniform (pvParameter polynomial_fast npow)
open SchurSlice (W)
open EffectiveLibraryBits (Fast)
open Recursion (radius weight)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
  {p : ℝ} {s : Source} {D : MainCount.Driver} {F : Shears (2+p)}
  {n b L g : ℕ} {C : Circuit n} {ys l : List ℕ}
  {A Q : Polynomial ℕ}

def stride (p : ℝ) (A : Polynomial ℕ) (z : ℕ) :=
  binarySegment ((OriginalAlphabet.Fan.Request.dim z)^2) (OriginalAlphabet.Fan.Request.dim z) (compression p (A.eval (OriginalAlphabet.Fan.Request.level z)))

theorem stride_fast (p : ℝ) (A : Polynomial ℕ) : Fast (stride p A) := by
  have hd : Fast OriginalAlphabet.Fan.Request.dim := OriginalAlphabet.Fan.Request.input_fast.snd.snd.snd.fst
  exact compression_fast p (npow hd 2) hd ((polynomial_fast A).comp OriginalAlphabet.Fan.Request.level_fast)

attribute [local irreducible] Nat.unpair Nat.sqrt OriginalAlphabet.Fan.Request.dim OriginalAlphabet.Fan.Request.level fan
theorem stride_eq (h : Paid s F D U (stride p A) 1 10 growthRate (b^2) b L C g l ys) :
    ∀ y ∈ ys, stride p A (fan y) = binarySegment (b^2) b (compression p (A.eval L)) := by
  intro y hy
  have ht := all_active h.forward y hy
  have hd : OriginalAlphabet.Fan.Request.dim (fan y) = b :=
    (fan_dim y).trans (ht.elim (fun x => x.2.1) (fun x => x.2.1))
  rw [stride,hd,h.level y hy]

def room := registerRule (fanAccuracy 1 10) growthRate + Polynomial.X

def reserve (Q : Polynomial ℕ) := (rescale Q).comp room

theorem local_price (h : Rate p U Q) (hp : 0 < p)
    (hb : 2 ≤ b) (hl : Nat.clog 2 b ≤ L)
    (ha : 2 ≤ A.eval L) (hq : (reserve Q).eval L ≤ A.eval L) :
    Local p U (b^2) b (A.eval L) L := by
  intro i q hi hs hq' hu
  have he : 2 ≤ b^2 := hb.trans (le_self_pow₀ (by omega) (by decide))
  have ht := hs.trans (MainInstall.Ticket.clip hp ha he).le
  have hr : Nat.clog 2 b ≤ room.eval L := by
    rw [room,Polynomial.eval_add,Polynomial.eval_X]
    exact hl.trans (Nat.le_add_left ..)
  have ht' : q ≤ 2^(3*room.eval L+8) := by
    refine hu.trans ?_
    rw [MainInstall.Ticket.limit,room,Polynomial.eval_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hcost : Q.eval (Nat.clog 2 (2*i*q)) ≤ A.eval L := by
    rw [reserve,Polynomial.eval_comp,rescale_eval] at hq
    exact (SmallCost.eval_mono _ (index_digits hr ht ht')).trans hq
  have hm : (1:ℝ) ≤ (A.eval L : ℕ) := by exact_mod_cast (by omega : 1 ≤ A.eval L)
  have hk : ((A.eval L:ℕ):ℝ) ≤ 16*((A.eval L:ℕ):ℝ)^ratePower p :=
    (le_self_pow₀ hm (by unfold ratePower;omega)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  refine (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans ((h i q hi hq').trans ?_)
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hcost).trans hk)
    (by unfold weight radius; positivity)

theorem square_weight (hb : 2 ≤ b) :
    weight p (b^2) b = (b:ℝ)^(2+p) := by
  have hpos : (0:ℝ) < b := by positivity
  rw [weight,radius,Nat.cast_pow,Real.sqrt_sq hpos.le,min_self,Real.rpow_add hpos,
    Real.rpow_two]

theorem square_radius (b : ℕ) : radius (b^2) b = b := by
  rw [radius,Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _),min_self]

end FourierSchur.ExteriorFlow.Exchange.Orbit

end
end

-- Main Install Seed
section

/-! A concrete base interval can contain many real Fourier calls. Its
tariff uses the length of the generated list and the registered precision,
independently of any recursive family hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7800
noncomputable section
namespace FourierSchur.MainInstall.Family
open Model OriginalAlphabet SmallUniform
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open PulseSlot.Variable.Physical.Digit.Unified (growthRate)
open Query.Wire (fanAccuracy)
open Vacua.Print (registerRule)
open MainTensor (Shears compression binarySegment)
open Ticket (Local Tariff)
open Recursive (Narrow)
variable {p : ℝ} {m w b L : ℕ}

def degree := registerRule (fanAccuracy 1 10) growthRate

theorem root_pay (hp : 0 < p) :
    ∃ A : Polynomial ℕ, ∀ {m w b L : ℕ}, A.eval L ≤ b →
      binarySegment m w (compression p b) ≤ min b (2^(2*degree.eval L)) →
      Local p psRoot m w b L := by
  obtain ⟨P,hP⟩ := Ticket.leaf_length
  refine ⟨P.comp degree,?_⟩
  intro m w b L hb hs i q hi ht hq hu
  rw [Polynomial.eval_comp] at hb
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (ht.trans hs)
  rw [psRoot,MainTensor.cast_length]
  case e => exact SmallUniform.psRootWidth _
  exact Ticket.leaf_price hp hi h₁ ((hP hi hq h₂ hu).trans (Nat.mul_le_mul_left _ hb))

theorem installed_seed (hτ : Rank.omega < 2+p) :
    ∃ (F : Shears (2+p)) (D : MainCount.Driver) (P R G A : Polynomial ℕ),
      F.Compact D ∧ Narrow psRoot P ∧ Standard F D P R G ∧
      ∀ {m w b L : ℕ}, 2 ≤ m → 1 ≤ w → A.eval L ≤ b →
        binarySegment m w (compression p b) ≤ min b (2^(2*degree.eval L)) →
        Settled F D psRoot R G m w b L := by
  have hp : 0 < p := by linarith [Rank.two_le_omega]
  obtain ⟨F,D,P,R,G,Q,hF,hP,h,hQ⟩ := standard_seed hτ
  obtain ⟨A,hA⟩ := root_pay hp
  refine ⟨F,D,P,R,G,tariffPoly G Q+A,hF,hP,h,?_⟩
  intro m w b L hm hw hb hs
  rw [Polynomial.eval_add] at hb
  exact h.settle hQ hP hp hm hw ((Nat.le_add_right _ _).trans hb)
    (hA ((Nat.le_add_left _ _).trans hb) hs)

end FourierSchur.MainInstall.Family

end
end

-- Exterior Flow Orbit Children
section

/-! Reprice the physical descendants of one square request at their
actual precision keys. The factor thirty covers the controlled occurrences. -/
set_option autoImplicit false
set_option maxHeartbeats 1720000
set_option maxRecDepth 7350
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Boost
open Model (Circuit)
open MainInstall (Source)
open MainInstall.Ticket (Paid all_active index_digits rescale_eval dense childFee
  child_small hops invoice_bound loaded loaded_weight loaded_rank)
open MainInstall.Recursive (Rate)
open MainTensor (Shears)
open PulseSlot.Variable.Physical.Query.Wire (fan fan_dim)
open PulseSlot.Variable.Physical.Digit.Unified (growthRate)
open SmallUniform (pvParameter)
open SchurSlice (W)
open QueryPhysical (squares)
open Recursion (weight radius)
open RecursionNode (invoice invoice_flat tensorCalls)
open Orbit (reserve room)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
  {u p r : ℝ} {s : Source} {D : MainCount.Driver} {F : Shears (2+u)}
  {n b k L g : ℕ} {C : Circuit n} {ys l : List ℕ} {Q : Polynomial ℕ}
  (h : Paid s F D U (widthAt k) 1 10 growthRate (b^2) b L C g l ys)
include h

theorem segment_eq (hb : 1 ≤ b) :
    ∀ y ∈ ys, dense y → max 1 (widthAt k (fan y)) = size k b := by
  intro y hy _
  have ht := all_active h.forward y hy
  have hd := (fan_dim y).trans (ht.elim (fun x => x.2.1) (fun x => x.2.1))
  rw [widthAt,hd,max_eq_right (size_pos k hb)]

theorem child_rate (hu : Rate p U Q) (hb : 1 ≤ b) (hl : Nat.clog 2 b ≤ L) :
    ∀ x ∈ ys.flatMap (hops (widthAt k) 1 10 growthRate),
      ((U x).length:ℝ) ≤ childRate p ((reserve Q).eval L) x.1 x.2.1 := by
  rintro ⟨i,j,q⟩ hx
  obtain ⟨he,hi,hk⟩ := child_small hx (segment_eq h hb)
  change i = j at he
  subst j
  obtain ⟨hq,hq'⟩ := h.precision zero_le_one le_rfl hx
  have hr : Nat.clog 2 b ≤ room.eval L := by
    rw [room,Polynomial.eval_add,Polynomial.eval_X]
    exact hl.trans (Nat.le_add_left ..)
  have ht : q ≤ 2^(3*room.eval L+8) := by
    refine hq'.trans ?_
    simp only [MainInstall.Ticket.limit,room,Polynomial.eval_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : Q.eval (Nat.clog 2 (2*i*q)) ≤ (reserve Q).eval L := by
    rw [reserve,Polynomial.eval_comp,rescale_eval]
    exact SmallCost.eval_mono _ (index_digits hr (hk.trans (size_le k b)) ht)
  refine (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans ((hu i q hi hq).trans ?_)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) (by unfold weight radius; positivity)

theorem descendants (hu : Rate p U Q) (hb : 1 ≤ b) (hl : Nat.clog 2 b ≤ L)
    (hp : 0 ≤ p) (hs : (1-loss k/2)*p ≤ r) :
    30*(childFee U (ys.flatMap (hops (widthAt k) 1 10 growthRate)):ℝ) ≤
      (squares (loaded ys):ℝ) * ((b:ℝ)^r *
        (4*(2:ℝ)^⌈p/2⌉₊ * (((reserve Q).eval L:ℕ):ℝ))) := by
  have hn := invoice_bound (segment_eq h hb) (child_rate h hu hb hl)
  rw [invoice_flat] at hn
  exact hn.trans (quadratic_sum _ _ _ (fun a _ => child_bound hb hp hs _ a))

theorem loaded_total : squares (loaded ys) ≤ 30*squares l := by
  rw [← h.dimensions]
  exact loaded_weight _

theorem loaded_body {G : ℕ} (hb : 1 ≤ b) (hg : 1 ≤ G) (hu : 0 < u)
    (hc : ∀ a ∈ l, (a:ℝ) ≤ b*G) (hs : u+loss k ≤ r) :
    ((loaded ys).map (RecursionNode.residueCost u (size k b))).sum ≤
      (squares (loaded ys):ℝ) * ((b:ℝ)^r * ((2*(G:ℝ)^2+1)*(G:ℝ)^⌈u⌉₊)) := by
  refine quadratic_sum _ _ _ ?_
  intro a ha
  exact body_bound hb hg (hc a (h.dimensions ▸ loaded_rank ha)) hu hs

end FourierSchur.ExteriorFlow.Exchange.Boost

end
end

-- Exterior Flow Orbit Meter
section

/-! Certify all square instances with a single binary printer. Charging
uses the very fan keys that occur in the machine's expanded gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 2160000
set_option maxRecDepth 8200
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1600
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Orbit
open Model (Circuit dagger)
open MainInstall (Source)
open MainInstall.Ticket (Local Paid Installed charge)
open MainInstall.Recursive (Narrow Rate)
open MainInstall.Family (Standard tariffPoly tariffPoly_lower)
open MainTensor (Shears allowance)
open PulseSlot.Variable.Physical.Digit (request)
open PulseSlot.Variable.Physical.Digit.Unified (poolWith Supplied Range Receipt callsAt growthRate)
open SmallUniform (pvParameter)
open SchurSlice (W)
open Recursion (radius)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
  {p : ℝ} {s : Source} {D : MainCount.Driver} {F : Shears (2+p)}
  {b L : ℕ} {V : ℕ → Σ n, Circuit n}
  {A P Q R G : Polynomial ℕ}

theorem meter (hp : 0 < p) (hi : Installed s F D U (stride p A) R)
    (hv : Supplied (e:=s) 1 10 growthRate V G)
    (ht : MainInstall.Ticket.Tariff F D 1 10 growthRate Q)
    (hb : 2 ≤ b) (hl : Range 1 10 growthRate L (b^2) b)
    (ha : (tariffPoly G Q).eval L ≤ A.eval L) :
    let v := V (request L (b^2) b b)
    let l := callsAt 1 10 growthRate (request L (b^2) b b)
    Receipt (poolWith (engine:=s) 1 10 growthRate (b^2) b L) v 1 10 growthRate L (b^2) b b G ∧
      ∃ g ≤ b^2*G.eval L, ∃ ys, Paid s F D U (stride p A) 1 10 growthRate (b^2) b L v.2 g l ys ∧
      (Local p U (b^2) b (A.eval L) L →
        (v.2.length:ℝ) ≤ allowance p (A.eval L) (b^2) b ∧
        ((dagger v.2).length:ℝ) ≤ allowance p (A.eval L) (b^2) b) := by
  intro v l
  have hr := hv.2 (b^2) b L hl (b^2) b (by positivity) le_rfl le_rfl
  refine ⟨hr,?_⟩
  obtain ⟨_,_,⟨g,hg,hbill,_⟩,hs,hcap⟩ := hr
  obtain ⟨ys,hpaid⟩ := MainInstall.Ticket.charge hi zero_le_one le_rfl hbill.extend
  refine ⟨g,hg,ys,hpaid,?_⟩
  intro hloc
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hb₁ : (0:ℝ) < b := by positivity
  have hm : 2 ≤ b^2 := hb.trans (le_self_pow₀ (by omega) (by decide))
  have hl' : b^2*G.eval L ≤ b^2*(2*G.eval L) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide))
  have hdim : ∀ d ∈ l, (d:ℝ) ≤ radius (b^2) b * ((2*G.eval L:ℕ):ℝ) := by
    intro d hd
    refine (hcap d hd).trans ?_
    rw [square_radius,Nat.cast_pow,sq,mul_div_cancel_right₀ _ hb₁.ne',max_eq_right hb']
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by decide)))
      hb₁.le
  obtain ⟨h₂,hf⟩ := tariffPoly_lower G Q L
  simpa only [RecursionNode.invoice,List.map_nil,List.sum_nil,add_zero] using
    hpaid.total (calls:=[]) hp hm (by omega) (h₂.trans ha) ht (hf.trans ha)
      (hg.trans hl') (hs.trans hl') hdim hloc (stride_eq hpaid) (by simp) (by simp)

theorem package (hτ : Rank.omega < 2+p) (hu : Narrow U P) (Q₀ : Polynomial ℕ) :
    ∃ (s : Source) (V : ℕ → Σ n, Circuit n) (G A : Polynomial ℕ),
      Supplied (e:=s) 1 10 growthRate V G ∧
      ∀ b L : ℕ, 2 ≤ b → Range 1 10 growthRate L (b^2) b →
      let v := V (request L (b^2) b b)
      2 ≤ A.eval L ∧ (reserve Q₀).eval L ≤ A.eval L ∧
        (Local p U (b^2) b (A.eval L) L →
          (v.2.length:ℝ) ≤ allowance p (A.eval L) (b^2) b ∧
          ((dagger v.2).length:ℝ) ≤ allowance p (A.eval L) (b^2) b) := by
  have hp : 0 < p := by linarith [Rank.two_le_omega]
  obtain ⟨F,D,Q,hf,ht,_⟩ := MainInstall.Family.at_node hτ
  obtain ⟨R,G,h⟩ := MainInstall.Family.standard F D hf P
  let A := tariffPoly G Q + reserve Q₀
  obtain ⟨s,V,hi,_,_,hv⟩ := h hu (stride_fast p A)
  refine ⟨s,V,G,A,hv,?_⟩
  intro b L hb hl v
  have he : (tariffPoly G Q).eval L ≤ A.eval L := by
    simp only [A,Polynomial.eval_add]
    exact Nat.le_add_right ..
  obtain ⟨_,_,_,_,_,hbill⟩ := meter hp hi hv ht hb hl he
  refine ⟨(tariffPoly_lower G Q L).1.trans he,?_,hbill⟩
  simp only [A,Polynomial.eval_add]
  exact Nat.le_add_left ..

end FourierSchur.ExteriorFlow.Exchange.Orbit

end
end

-- Exterior Flow Orbit Physical
section

/-! Retain the real input while changing just the classical request
for the physical square-position printer. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 8100
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1550
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Orbit
open Model (Circuit)
open MainInstall (Source)
open MainTensor (allowance ratePower)
open PulseSlot.Variable.Physical.Digit (request floorLevel)
open PulseSlot.Variable.Physical.Digit.Unified (scale scale_level scale_exponent bitsAt
  linear_time Supplied growthRate precise real_reference)
open ExteriorJoin (SwapAction)
open ExteriorMask (device device_range clock_slope real_swap exponent_mono relax)
variable {s : Source} {V : ℕ → Σ n, Circuit n} {G A : Polynomial ℕ}
    {b t : ℕ} {p : ℝ}

def start := max 32 (max (floorLevel 1 10 growthRate)
  (QueryPulseThreshold.threshold (1+4+6) 1 10))
def width := bitsAt 1 10 (scale 4) * start
def level (t : ℕ) := scale 4 * (start*(2*t))

theorem start_min : 32 ≤ start := le_max_left _ _
theorem start_pos : 1 ≤ start := le_trans (by decide) start_min
theorem start_floor : floorLevel 1 10 growthRate ≤ start :=
  (le_max_left ..).trans (le_max_right ..)
theorem width_min : 32 ≤ width := clock_slope start_min

theorem short_clock (he : (b:ℝ) ≤ Real.exp t) :
    (b:ℝ) ≤ Real.exp (2*((2*t:ℕ):ℝ)) := by
  refine he.trans (Real.exp_le_exp.mpr ?_)
  push_cast
  linarith [show (0:ℝ) ≤ t by positivity]

theorem level_digits (he : (b:ℝ) ≤ Real.exp t) : Nat.clog 2 b ≤ level t := by
  have hh : b ≤ 2^(2*t) := by exact_mod_cast he.trans (MainSwap.clock_bound t)
  exact ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hh).trans
    ((Nat.le_mul_of_pos_left (2*t) start_pos).trans (scale_level 4 _))

theorem square_run (hv : Supplied (e:=s) 1 10 growthRate V G)
    (hb : 1 ≤ b) (ht : 1 ≤ t) (he : (b:ℝ) ≤ Real.exp t) :
    SwapAction (ExteriorMask.device V start b (2*t)).2 (width*(2*t)) (b^2) b
      (Real.exp (-((2*t:ℕ):ℝ))) := by
  have hb' : 0 < b := by omega
  have ht' : 0 < 2*t := by omega
  have hr := device_range start_min start_floor hb' ht' (short_clock he)
  have hc := hv.2 _ _ _ hr _ b (by positivity : 0 < b^2) le_rfl le_rfl
  have hl : QueryPulseThreshold.threshold (1+4+6) 1 10 ≤ level t :=
    ((le_max_right ..).trans (le_max_right ..) :
      QueryPulseThreshold.threshold (1+4+6) 1 10 ≤ start).trans
        ((Nat.le_mul_of_pos_right start ht').trans (scale_level _ _))
  obtain ⟨hk,hj⟩ := exponent_mono (short_clock he) start_pos
  have hx := scale_exponent 4 (start*(2*t))
  have hy := precise (A:=1) (r:=10) hl (hk.trans hx) (hj.trans hx)
    (by positivity : 0 < b^2) hb'
  have hz := real_swap (real_reference.{0} hc.1 hb' (Real.exp_pos _).le hy)
  rw [width,Nat.mul_assoc,← linear_time]
  refine relax hz (Real.exp_le_exp.mpr ?_)
  rw [neg_one_mul]
  exact neg_le_neg (Nat.cast_le.mpr
    ((Nat.le_mul_of_pos_left (2*t) start_pos).trans (scale_level 4 _)))

def price (p : ℝ) (A : Polynomial ℕ) :=
  16 * (A.comp (Polynomial.C (scale 4*start*2) * Polynomial.X))^ratePower p

theorem allowance_eq (hb : 2 ≤ b) :
    allowance p (A.eval (level t)) (b^2) b =
      (b:ℝ)^(2+p) * (((price p A).eval t:ℕ):ℝ) := by
  rw [allowance,square_weight hb]
  simp only [price,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,
    Polynomial.eval_comp,Polynomial.eval_C,Polynomial.eval_X,level,Nat.mul_assoc,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

end FourierSchur.ExteriorFlow.Exchange.Orbit

end
end

-- Exterior Flow Orbit Envelope
section

/-! The incoming elementary charge, sparse calls, tensor arithmetic,
and Fourier calls all use one common polynomial envelope. -/
set_option autoImplicit false
set_option maxHeartbeats 2530000
set_option maxRecDepth 7950
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Boost
open Model (Circuit)
open MainInstall (Source)
open MainInstall.Ticket (Paid all_active Tariff childFee ordinary_sum loaded)
open MainInstall.Recursive (Rate)
open MainTensor (Shears)
open PulseSlot.Variable.Physical.Digit.Unified (growthRate)
open OriginalAlphabet.SparseFees (fanPrice)
open SmallUniform (pvParameter)
open SchurSlice (W)
open QueryPhysical (squares)
open Orbit (reserve)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
  {u p r : ℝ} {s : Source} {D : MainCount.Driver} {F : Shears (2+u)}
  {n b k L g : ℕ} {C : Circuit n} {ys l : List ℕ} {G Q T : Polynomial ℕ}

def surcharge := fanPrice 1 10 growthRate

def assembled (G S T R : Polynomial ℕ) (i j : ℕ) : Polynomial ℕ :=
  G + (G*S + 30*G*((2*(G+1)^2+1)*(G+1)^i)*T) + 30*G*(4*2^j*R)

def envelope (u p : ℝ) (G T Q : Polynomial ℕ) :=
  assembled G surcharge T (reserve Q) ⌈u⌉₊ ⌈p/2⌉₊

theorem aggregate {m h s w X Y Z W V : ℝ} (hb : 1 ≤ b) (hr : 0 ≤ r)
    (hh : h ≤ (b:ℝ)^2*X) (hs : s ≤ (b:ℝ)^2*X) (hw : w ≤ 30*s)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) (hW : 0 ≤ W) (hV : 0 ≤ V)
    (cost : m ≤ h+(s*Y+w*((b:ℝ)^r*Z)*W)+w*((b:ℝ)^r*V)) :
    m ≤ (b:ℝ)^(2+r)*(X+(X*Y+30*X*Z*W)+30*X*V) := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have h₁ := Real.one_le_rpow hb' hr
  have h₂ : (b:ℝ)^2*X ≤ (b:ℝ)^2*X*(b:ℝ)^r :=
    le_mul_of_one_le_right (by positivity) h₁
  have h₃ := hw.trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  refine cost.trans ((add_le_add (add_le_add (hh.trans h₂) (add_le_add
      (mul_le_mul_of_nonneg_right (hs.trans h₂) hy)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (by positivity)) hW)))
    (mul_le_mul_of_nonneg_right h₃ (by positivity))).trans_eq ?_)
  rw [Real.rpow_add (by positivity : (0:ℝ)<b),Real.rpow_two]
  ring

theorem poly_eval (G S T R : Polynomial ℕ) (i j L : ℕ) :
    (((assembled G S T R i j).eval L : ℕ):ℝ) =
    (G.eval L:ℕ)+(((G.eval L:ℕ):ℝ)*(S.eval L:ℕ)+
    30*(G.eval L:ℕ)*((2*(((G.eval L:ℕ).succ):ℝ)^2+1)*(((G.eval L:ℕ).succ):ℝ)^i)*(T.eval L:ℕ))+
    30*(G.eval L:ℕ)*(4*(2:ℝ)^j*(R.eval L:ℕ)) := by
  simp only [assembled,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_ofNat,Polynomial.eval_one,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_succ,Nat.cast_one,Nat.cast_ofNat]

theorem estimate (G S T R : Polynomial ℕ) (i j L : ℕ) (m l : ℝ)
    (h : m ≤ l*((G.eval L:ℕ)+(((G.eval L:ℕ):ℝ)*(S.eval L:ℕ)+
    30*(G.eval L:ℕ)*((2*(((G.eval L:ℕ).succ):ℝ)^2+1)*(((G.eval L:ℕ).succ):ℝ)^i)*(T.eval L:ℕ))+
    30*(G.eval L:ℕ)*(4*(2:ℝ)^j*(R.eval L:ℕ)))) : m ≤ l*(((assembled G S T R i j).eval L : ℕ):ℝ) := by
  rw [poly_eval]
  exact h

attribute [local irreducible] widthAt MainInstall.Ticket.loaded
theorem priced (h : Paid s F D U (widthAt k) 1 10 growthRate (b^2) b L C g l ys)
    (ht : Tariff F D 1 10 growthRate T) (hU : Rate p U Q)
    (hb : 1 ≤ b) (hl : Nat.clog 2 b ≤ L) (hu : 0 < u) (hp : 0 ≤ p)
    (hr : u+loss k ≤ r) (hr' : (1-loss k/2)*p ≤ r)
    (hg : g ≤ b^2*G.eval L) (hs : squares l ≤ b^2*G.eval L)
    (hc : ∀ a ∈ l, (a:ℝ) ≤ b*((G.eval L+1:ℕ):ℝ)) :
    (C.length:ℝ) ≤ (b:ℝ)^(2+r)*(((envelope u p G T Q).eval L:ℕ):ℝ) := by
  have he := ordinary_sum ht ys (segment_eq h hb) (all_active h.forward)
  rw [h.dimensions,Nat.cast_mul] at he
  have hh := loaded_body h hb (Nat.succ_pos (G.eval L)) hu hc hr
  have hj := descendants h hU hb hl hp hr'
  have hm := (Nat.cast_le (α:=ℝ)).mpr h.forward_cost
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hm
  have hc' := hm.trans (add_le_add (add_le_add le_rfl
    (he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))))) hj)
  have hn : 0 ≤ r := by linarith [loss_pos k]
  have ha : (g:ℝ) ≤ (b:ℝ)^2*((G.eval L:ℕ):ℝ) := by exact_mod_cast hg
  have hb' : (squares l:ℝ) ≤ (b:ℝ)^2*((G.eval L:ℕ):ℝ) := by exact_mod_cast hs
  have hw : (squares (loaded ys):ℝ) ≤ 30*(squares l:ℝ) := by exact_mod_cast loaded_total h
  have hv := aggregate hb hn ha hb' hw (Nat.cast_nonneg _) (by positivity)
    (by positivity) (by positivity) (by positivity) hc'
  have htest := estimate G (fanPrice 1 10 growthRate) T (reserve Q) ⌈u⌉₊ ⌈p/2⌉₊ L
    C.length ((b:ℝ)^(2+r)) hv
  unfold envelope surcharge
  exact htest

end FourierSchur.ExteriorFlow.Exchange.Boost

end
end

-- Exterior Flow Orbit Capacity
section

/-! A polynomial tape bound on every positive key. An out-of-range
key is sent to the one-letter case if its binary length is too large. -/
set_option autoImplicit false
set_option maxHeartbeats 1720000
set_option maxRecDepth 7950
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Boost
open Model (Circuit)
open MainInstall (Source)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open PulseSlot.Variable.Physical.Digit.Unified (Supplied Generated growthRate scale)
open ExteriorMask (device device_print device_range)
open Orbit (level start width start_min start_floor short_clock level_digits)
open Pad (issue issue_print space)
open SmallUniform (index_fast)
open OriginalAlphabet.GridPrinter (fmul)
open EffectiveLibraryBits EffectiveLibraryTime Computability
open EffectiveLibraryBinary (nat_le)
variable {s : Source} {V : ℕ → Σ n, Circuit n} {G A : Polynomial ℕ} {a b t : ℕ}

def safe (b t : ℕ) := if Nat.clog 2 b ≤ 2*t then b else 1

theorem safe_fast : Fast (fun z => safe (Nat.unpair z).1 (Nat.unpair z).2) :=
  A2TM.choose (nat_le.comp ((index_fast.comp TMPair.unpair.fst).pair
    (fmul (fast_const 2) TMPair.unpair.snd))) TMPair.unpair.fst (fast_const 1)

theorem safe_ok (he : (b:ℝ) ≤ Real.exp t) : safe b t = b := by
  have hh : b ≤ 2^(2*t) := by exact_mod_cast he.trans (MainSwap.clock_bound t)
  exact if_pos ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hh)

theorem safe_range (hb : 1 ≤ b) (t : ℕ) :
    1 ≤ safe b t ∧ safe b t ≤ b ∧ Nat.clog 2 (safe b t) ≤ 2*t ∧
    (safe b t:ℝ) ≤ Real.exp (2*((2*t:ℕ):ℝ)) := by
  have hh : 1 ≤ safe b t ∧ safe b t ≤ b ∧ Nat.clog 2 (safe b t) ≤ 2*t := by
    unfold safe
    split <;> simp_all
  have ht := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hh.2.2
  refine ⟨hh.1,hh.2.1,hh.2.2,?_⟩
  have h₂ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h₂ (2*t)
  rw [← Real.exp_nat_mul,mul_one] at hu
  exact (show (safe b t:ℝ) ≤ 2^(2*t) by exact_mod_cast ht).trans
    (hu.trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) (2*t)])))

def actual (V : ℕ → Σ n, Circuit n) (z : ℕ) :=
  let t := (Nat.unpair z).2
  issue (ExteriorMask.device V Orbit.start) width (safe (Nat.unpair z).1 t) t (32*t)

theorem actual_print (hv : Generated V) : Generated (actual V) :=
  issue_print (ExteriorMask.device_print hv Orbit.start) width safe_fast TMPair.unpair.snd
    (fmul (fast_const 32) TMPair.unpair.snd)

theorem actual_pos (V : ℕ → Σ n, Circuit n) (z : ℕ) : 1 ≤ (actual V z).1 := by
  simp only [actual,issue,space,nativeWidth]
  omega

def lift (P : Polynomial ℕ) := P.comp (Polynomial.C (scale 4*Orbit.start*2)*Polynomial.X)

theorem lift_eval (P : Polynomial ℕ) (t : ℕ) : (lift P).eval t = P.eval (Orbit.level t) := by
  simp only [lift,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    Orbit.level,Nat.mul_assoc]

def tape (G : Polynomial ℕ) := Polynomial.C (80+4*width)*Polynomial.X + lift G

theorem extra (ha : 1 ≤ a) (ht : 1 ≤ t) (hc : Nat.clog 2 a ≤ 2*t) :
    nativeWidth (32*t) (a^2) a + (2*(width*(2*t))+4) ≤ a^2*((80+4*width)*t) := by
  have ha' : 1 ≤ a^2 := one_le_pow₀ ha
  have hl : t ≤ a^2*t := Nat.le_mul_of_pos_left _ ha'
  have hu : a^2 ≤ a^2*t := Nat.le_mul_of_pos_right _ ht
  have hw := Nat.mul_le_mul_left width hl
  have hg := Nat.mul_le_mul_left (a^2+a^2) hc
  unfold nativeWidth
  nlinarith only [hl,hu,hw,hg,ht]

theorem actual_space (hv : Supplied (e:=s) 1 10 growthRate V G)
    (hb : 1 ≤ b) (ht : 1 ≤ t) :
    (actual V (Nat.pair b t)).1 ≤ b^2 * (tape G).eval t := by
  obtain ⟨ha,hb',hc,he⟩ := safe_range hb t
  have hr := device_range start_min start_floor ha (by omega : 0<2*t) he
  have hs := hv.2 _ _ _ hr _ _ (by positivity : 0 < (safe b t)^2) le_rfl le_rfl
  simp only [actual,Nat.unpair_pair,issue,space]
  rw [← Nat.add_assoc,tape,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,lift_eval]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb' 2))
  rw [Nat.mul_add]
  exact Nat.add_le_add (extra ha ht hc) hs.2.1

end FourierSchur.ExteriorFlow.Exchange.Boost

end
end

-- Exterior Flow Orbit Issued
section

/-! Lifting physical square costs to a reciprocal-accuracy printer.
The child occurrences used to verify the length bound are strictly smaller
than the current square capacity. -/
set_option autoImplicit false
set_option maxHeartbeats 241000
set_option maxRecDepth 8100
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Orbit
open Model (Circuit)
open MainInstall.Ticket (Local)
open MainInstall.Recursive (Narrow Rate)
open MainTensor (binarySegment compression)
open PulseSlot.Variable.Physical.Digit.Unified (Generated)
open SmallUniform (pvParameter)
open SchurSlice (W)
open ExteriorMask (device device_print device_range)
open ExteriorJoin (SwapAction)
open MainSwap (Hypothesis precision)
open Pad (issue issue_length issue_action exponent writer writer_print)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
  {p τ : ℝ} {P Q : Polynomial ℕ}

theorem issued (hτ : Rank.omega < 2+p) (hu : Narrow U P) (Q : Polynomial ℕ) :
    ∃ (V : ℕ → Σ n, Circuit n) (A : Polynomial ℕ),
      Generated V ∧
      ∀ b t : ℕ, 2 ≤ b → 1 ≤ t → (b:ℝ) ≤ Real.exp t →
        let Y := ExteriorMask.device V start b (2*t)
        let g := A.eval (level t)
        2 ≤ g ∧ (reserve Q).eval (level t) ≤ g ∧
        binarySegment (b^2) b (compression p g) < b^2 ∧
        SwapAction Y.2 (width*(2*t)) (b^2) b (Real.exp (-((2*t:ℕ):ℝ))) ∧
        (Local p U (b^2) b g (level t) →
          (Y.2.length:ℝ) ≤ (b:ℝ)^(2+p) * (((price p A).eval t:ℕ):ℝ)) := by
  have hp : 0 < p := by linarith [Rank.two_le_omega]
  obtain ⟨s,V,G,A,hv,h⟩ := package hτ hu Q
  refine ⟨V,A,hv.1,?_⟩
  intro b t hb ht he Y g
  have hl := device_range start_min start_floor (by omega : 0<b)
    (by omega : 0<2*t) (short_clock he)
  obtain ⟨h₂,hr,hc⟩ := h b _ hb hl
  have hm : 2 ≤ b^2 := hb.trans (le_self_pow₀ (by omega) (by decide))
  exact ⟨h₂,hr,MainInstall.Ticket.clip hp h₂ hm,square_run hv (by omega) ht he,
    fun hloc => (hc hloc).1.trans_eq (allowance_eq hb)⟩

theorem writer_pair (V : ℕ → ℕ → Σ n, Circuit n) (c b q : ℕ) :
    writer V c (Nat.pair b q) = issue V c b (exponent b q) (precision b q) := by
  unfold writer
  rw [Nat.unpair_pair]

attribute [local irreducible] Pad.issue ExteriorMask.device ExteriorJoin.SwapAction
theorem recursive (hτ : Rank.omega < 2+p) (hu : Narrow U P) (Q : Polynomial ℕ) :
    ∃ (D : ℕ → Σ n, Circuit n) (A : Polynomial ℕ) (C : ℝ) (d : ℕ),
      Generated D ∧ 0 < C ∧
      ∀ b q : ℕ, 2 ≤ b → 3 ≤ q →
        let Y := D (Nat.pair b q)
        let L := level (exponent b q)
        let g := A.eval L
        2 ≤ g ∧ (reserve Q).eval L ≤ g ∧
        binarySegment (b^2) b (compression p g) < b^2 ∧
        SwapAction Y.2 (precision b q) (b^2) b (1/(q:ℝ)) ∧
        (Local p U (b^2) b g L →
          (Y.2.length:ℝ) ≤ (b:ℝ)^(2+p) * (C * Real.log ((b:ℝ)*q)^d)) := by
  obtain ⟨V,A,hv,h⟩ := issued hτ hu Q
  obtain ⟨C,d,hC,hlog⟩ := Pad.logarithmic (Pad.tariff width (price p A))
  refine ⟨writer (ExteriorMask.device V start) width,A,C,d,writer_print (device_print hv start) width,hC,?_⟩
  intro b q hb hq Y L g
  obtain ⟨ht,he,hε⟩ := Pad.range hb hq
  obtain ⟨h₂,hr,hk,ha,hc⟩ := h b _ hb ht he
  refine ⟨h₂,hr,hk,?_,?_⟩
  · unfold Y
    rw [writer_pair]
    refine ExteriorMask.relax (issue_action (V:=ExteriorMask.device V start) (b:=b) (c:=width) (p:=precision b q) (t:=exponent b q) (by omega) ht he le_rfl ?_ ha) hε
    exact Nat.mul_le_mul (le_trans (by decide : 16 ≤ 32) width_min)
      (Nat.le_mul_of_pos_left (exponent b q) (by decide : 0 < 2))
  intro hloc
  unfold Y
  rw [writer_pair]
  have hp : 0 ≤ 2+p := by linarith [Rank.two_le_omega]
  exact (issue_length (V:=ExteriorMask.device V start) (P:=price p A) (b:=b) (t:=exponent b q) hp (by omega) (hc hloc) (precision b q) width).trans
    (mul_le_mul_of_nonneg_left (hlog b q hb hq) (by positivity))

theorem transfer (hτ : Rank.omega < 2+p) (hu : Narrow U P) (hcost : Rate p U Q) :
    Hypothesis (2+p) := by
  obtain ⟨V,A,hv,h⟩ := issued hτ hu Q
  have hp : 0 < p := by linarith [Rank.two_le_omega]
  refine Pad.hypothesis (P:=price p A) (by linarith) width_min (device_print hv start) ?_
  intro b t hb ht he
  obtain ⟨h₂,hr,_,ha,hc⟩ := h b t hb ht he
  exact ⟨hc (local_price hcost hp hb (level_digits he) h₂ hr),ha⟩

theorem from_fourier (hτ : Rank.omega < τ) (hu : Narrow U P) (hcost : Rate (τ-2) U Q) :
    Hypothesis τ := by
  have he : 2+(τ-2) = τ := by ring
  have h := transfer (p:=τ-2) (by rw [he]; exact hτ) hu hcost
  rwa [he] at h

end FourierSchur.ExteriorFlow.Exchange.Orbit

end
end

-- Exterior Flow Orbit Improve
section

/-! One finite improvement. Both space and time concern the same
uniform circuit, including padding, sign extension, and reversal. -/
set_option autoImplicit false
set_option maxHeartbeats 2510000
set_option maxRecDepth 8750
set_option synthInstance.maxHeartbeats 305000
set_option synthInstance.maxSize 1750
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange
open Model (Circuit)
open MainInstall (Source)
open MainInstall.Recursive (Narrow Rate)
open MainInstall.Ticket (Tariff Installed charge)
open MainTensor (Shears)
open PulseSlot.Variable.Physical.Digit (request)
open PulseSlot.Variable.Physical.Digit.Unified (Supplied growthRate Range)
open ExteriorMask (device device_range)
open MainPhysical.Improve (step)
open SmallUniform (pvParameter)
open SchurSlice (W)
open Orbit (level start start_min start_floor short_clock level_digits width width_min
  square_radius square_run)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
  {p u r : ℝ} {s : Source} {D : MainCount.Driver} {F : Shears (2+u)}
  {P Q R G T : Polynomial ℕ} {k a b L : ℕ} {V : ℕ → Σ n, Circuit n}

namespace Boost

theorem length (hi : Installed s F D U (widthAt k) R)
    (hv : Supplied (e:=s) 1 10 growthRate V G)
    (ht : Tariff F D 1 10 growthRate T) (hU : Rate p U Q)
    (hb : 1 ≤ b) (hL : Range 1 10 growthRate L (b^2) b)
    (hl : Nat.clog 2 b ≤ L) (hu : 0 < u) (hp : 0 ≤ p) :
    ((V (request L (b^2) b b)).2.length:ℝ) ≤
      (b:ℝ)^(2+MainPhysical.Improve.step u k p) * (((envelope u p G T Q).eval L:ℕ):ℝ) := by
  have he := hv.2 _ _ _ hL _ b (by positivity : 0 < b^2) le_rfl le_rfl
  obtain ⟨_,_,⟨g,hg,hbill,_⟩,hs,hcap⟩ := he
  obtain ⟨ys,hpaid⟩ := MainInstall.Ticket.charge hi zero_le_one le_rfl hbill.extend
  refine priced hpaid ht hU hb hl hu hp (le_max_left ..) (le_max_right ..) hg hs ?_
  intro a ha
  refine (hcap a ha).trans ?_
  have hb₁ : (1:ℝ) ≤ b := by exact_mod_cast hb
  rw [Nat.cast_pow,sq,mul_div_cancel_right₀ _ (by positivity : (b:ℝ) ≠ 0),
    max_eq_right hb₁]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ _)) (by positivity)

theorem actual_pair (V : ℕ → Σ n, Circuit n) (b t : ℕ) (h : (b:ℝ) ≤ Real.exp t) :
    actual V (Nat.pair b t) =
      Pad.issue (ExteriorMask.device V Orbit.start) Orbit.width b t (32*t) := by
  unfold actual
  rw [Nat.unpair_pair]
  dsimp only
  rw [safe_ok h]

attribute [local irreducible] Pad.issue ExteriorMask.device ExteriorJoin.SwapAction
theorem make (hr : 0 ≤ r) (hv : Supplied (e:=s) 1 10 growthRate V G)
    (h : ∀ b L : ℕ, 1 ≤ b → Range 1 10 growthRate L (b^2) b → Nat.clog 2 b ≤ L →
      ((V (request L (b^2) b b)).2.length:ℝ) ≤ (b:ℝ)^r * ((P.eval L:ℕ):ℝ)) :
    Book r := by
  obtain ⟨a,d,ha⟩ := SmallQFT.eval_power (Pad.tariff width (lift P))
  obtain ⟨hw,hd,hd'⟩ := actual_print hv.1
  refine ⟨(a:ℝ)+1,d,tape G,fun z => (actual V z).1,fun z => (actual V z).2,
    by positivity,hw,actual_pos V,hd,hd',?_,fun _ _ => actual_space hv⟩
  intro b t hb ht he
  have hl := device_range start_min start_floor hb (by omega : 0 < 2*t) (short_clock he)
  have hx : ((ExteriorMask.device V Orbit.start b (2*t)).2.length:ℝ) ≤ (b:ℝ)^r * (((lift P).eval t:ℕ):ℝ) := by
    rw [lift_eval]
    unfold ExteriorMask.device Orbit.level
    exact h b _ hb hl (level_digits he)
  have hz := Pad.issue_length (V:=ExteriorMask.device V Orbit.start) (P:=lift P) (t:=t) (b:=b) hr hb hx (32*t) width
  dsimp only
  rw [actual_pair V b t he]
  refine ⟨hz.trans ?_,Pad.issue_action (V:=ExteriorMask.device V Orbit.start) (b:=b) (t:=t) (c:=Orbit.width) (p:=32*t) hb ht he (by omega)
    (Nat.mul_le_mul width_min (Nat.le_mul_of_pos_left t (by decide : 0 < 2))) (square_run hv hb ht he)⟩
  unfold MainSwap.price
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hh : (((Pad.tariff width (lift P)).eval t:ℕ):ℝ) ≤ ((a*t^d:ℕ):ℝ) := Nat.cast_le.mpr (ha t ht)
  rw [Nat.cast_mul,Nat.cast_pow] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end Boost

theorem improve (hτ : Rank.omega < 2+u) (k : ℕ) (hp : 0 ≤ p)
    (hU : Narrow U P) (hr : Rate p U Q) :
    Book (2+MainPhysical.Improve.step u k p) := by
  have hu : 0 < u := by linarith [Rank.two_le_omega]
  have hstep : u+Boost.loss k ≤ MainPhysical.Improve.step u k p := le_max_left ..
  have hs : 0 ≤ 2+MainPhysical.Improve.step u k p := by linarith [Boost.loss_pos k]
  obtain ⟨F,D,T,hf,ht,_⟩ := MainInstall.Family.at_node hτ
  obtain ⟨R,G,h⟩ := MainInstall.Family.standard F D hf P
  obtain ⟨s,V,hi,_,_,hv⟩ := h hU (Boost.width_fast k)
  exact Boost.make (P:=Boost.envelope u p G T Q) hs hv
    (fun _ _ hb hL hl => Boost.length hi hv ht hr hb hL hl hu hp)

end FourierSchur.ExteriorFlow.Exchange

end
end
