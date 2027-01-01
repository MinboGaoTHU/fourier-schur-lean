import FourierSchur.CircuitAssembly.Xor
import FourierSchur.CircuitAssembly.Horner
import FourierSchur.CollectiveSwaps.WideBranches
import FourierSchur.Uniformity.PositiveVariableMiddleDecode
import FourierSchur.MatrixMultiplication.Compact
import FourierSchur.TensorPowers.Diagonal
import FourierSchur.Workspace.Ledger
import FourierSchur.TensorPowers.Rate
import FourierSchur.TensorPowers.SubstituteExact
import FourierSchur.CircuitAssembly.Budget
import FourierSchur.TensorPowers.Depth
import FourierSchur.ExteriorPowers.ExteriorTintPlace
import FourierSchur.CollectiveSwaps.Seed
import FourierSchur.CollectiveSwaps.WideOutput
import FourierSchur.CircuitAssembly.Charge
import FourierSchur.CircuitAssembly.DyadicBinary
import FourierSchur.Interactions.CollectiveSimulation
import FourierSchur.CircuitPrimitives.SmallQFTLog
import FourierSchur.RowOperations.RowHalvingPaidAssembly

-- Main Horner Supplied
section

/-! If the matrix is already supplied, its two signed components are
extended directly to the accumulator width. No Taylor approximation is
made. Both directions preserve the exact bit pattern of the control. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.MainHorner.Supplied

open Model Model.Generation EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
open MainShear (Family span)
open ShearGatesWords (Block pack read)
open ShearGatesNumbers (decode)
open ShearGatesCost (Reg)
open ShearGatesPhysical (relative)
open NandCompiler (join)
variable {n w p κ d q : ℕ} {τ : ℝ} {f g u e r : ℕ → ℕ}

theorem signed_extend (h : p ≤ w) (hw : 0 < w) (x : BitVec p) :
    (BitVec.ofInt w x.toInt).toInt = x.toInt := by
  have he : (2:ℤ)^(p-1) ≤ 2^(w-1) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact BitVec.toInt_ofInt_eq_self hw ((neg_le_neg he).trans (BitVec.le_toInt x))
    (BitVec.toInt_lt.trans_le he)

theorem widen_decode (h : p ≤ w) (hw : 0 < w) (d : ℕ) (x : Block n p) :
    decode d (pack w (read x)) = decode d x := by
  have he : read (pack w (read x)) = read x := by
    apply Prod.ext <;> ext i j <;> exact signed_extend h hw _
  rw [ShearGatesNumbers.decode,he,ShearGatesNumbers.decode]

def wrap (hn : 0 < n) (hp : 0 < p) (hw : 0 < w) (hq : 0 < q)
    (A : BinaryMap (regWidth n w q) (regWidth n w q)) :
    BinaryMap (regWidth n p q) (regWidth n p q) :=
  let X := duo (sp hn hp) (sp hn hp) (extend hn hp hw) (extend hn hp hw)
  let C := BinaryMap.fst (sz hn hp) (planeWidth n q)
  let Z := BinaryMap.snd (size n p) (pl hn hq)
  let B := BinaryMap.snd (size n w) (pl hn hq)
  C.pair (B.comp (A.comp ((X.comp C).pair Z)))

theorem wrap_run (hn : 0 < n) (hp : 0 < p) (hw : 0 < w) (hq : 0 < q)
    {A : BinaryMap (regWidth n w q) (regWidth n w q)} (x : Reg n p q) (y : Reg n w q)
    (ha : ComputesBits A (reg (pack w (read x.1),x.2)) (reg y)) :
    ComputesBits (wrap hn hp hw hq A) (reg x) (reg (x.1,y.2)) := by
  have C := ComputesBits.fst (sz hn hp) (block x.1) (join (block x.2.1) (block x.2.2))
  have Z := ComputesBits.snd (pl hn hq) (block x.1) (join (block x.2.1) (block x.2.2))
  have X := extended_run hn hp hw x.1
  exact C.pair ((ComputesBits.snd (pl hn hq) (block y.1)
    (join (block y.2.1) (block y.2.2))).comp (ha.comp ((X.comp C).pair Z)))

theorem wrap_print (hf : Fast f) (hp : Fast u) (hw : Fast g) (hq : Fast e)
    (hn : ∀ i, 0 < f i) (h₁ : ∀ i, 0 < u i) (h₂ : ∀ i, 0 < g i) (h₃ : ∀ i, 0 < e i)
    {A : ∀ i, BinaryMap (regWidth (f i) (g i) (e i)) (regWidth (f i) (g i) (e i))}
    (ha : WordPrinted A) :
    WordPrinted (fun i => wrap (hn i) (h₁ i) (h₂ i) (h₃ i) (A i)) := by
  have hs : ∀ i, 0 < span (f i) (u i) := fun i => sp (hn i) (h₁ i)
  have he := extend_print hf hp hw hn h₁ h₂
  have X := duo_print hs hs he he
  have C := WordPrinted.fst (zf hf hp) (pf hf hq) (fun i => sz (hn i) (h₁ i))
  have Z := WordPrinted.snd (zf hf hp) (pf hf hq) (fun i => pl (hn i) (h₃ i))
  have B := WordPrinted.snd (zf hf hw) (pf hf hq) (fun i => pl (hn i) (h₃ i))
  exact C.pair (B.comp (ha.comp ((X.comp C).pair Z)))

theorem wrap_count (hn : 0 < n) (hp : 0 < p) (hw : 0 < w) (hq : 0 < q)
    (A : BinaryMap (regWidth n w q) (regWidth n w q)) :
    (wrap hn hp hw hq A).count = A.count := by
  simp only [wrap,charge_p,charge_c,charge_l,charge_r,charge_d,charge_e,zero_add,add_zero]

def wide (p κ d : ℕ) := p+d+1+2*κ
theorem positive (p κ d : ℕ) : 0 < wide p κ d := by unfold wide; omega
theorem fit (p κ d : ℕ) : d+1+2*κ ≤ wide p κ d := by unfold wide; omega
theorem fits (p κ d : ℕ) : p ≤ wide p κ d := by unfold wide; omega

variable (F : Family τ) (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ)

def send (d : ℕ) :=
  wrap hn hp (positive p κ d) (two_pos hk)
    (pushTriple F hn (positive p κ d) (two_pos hk) (fit p κ d))

def undo (d : ℕ) :=
  wrap hn hp (positive p κ d) (two_pos hk)
    (pullTriple F hn (positive p κ d) (two_pos hk) (fit p κ d))

theorem send_run (d : ℕ) (x : Reg n p (2*κ)) :
    ComputesBits (send F hn hp hk d) (reg x) (reg (relative (decode d) (2*κ) x)) := by
  have h := pushTriple_run F hn (positive p κ d) (two_pos hk) (fit p κ d)
    (pack (wide p κ d) (read x.1),x.2)
  have H := wrap_run hn hp (positive p κ d) (two_pos hk) x _ h
  simp only [relative,Equiv.coe_fn_mk,widen_decode (fits p κ d) (positive p κ d)] at H
  exact H

theorem undo_run (d : ℕ) (x : Reg n p (2*κ)) :
    ComputesBits (undo F hn hp hk d) (reg x) (reg ((relative (decode d) (2*κ)).symm x)) := by
  have h := pullTriple_run F hn (positive p κ d) (two_pos hk) (fit p κ d)
    (pack (wide p κ d) (read x.1),x.2)
  have H := wrap_run hn hp (positive p κ d) (two_pos hk) x _ h
  simp only [relative,Equiv.coe_fn_symm_mk,widen_decode (fits p κ d) (positive p κ d)] at H
  exact H

def wires (d : ℕ) := bridgeRoom (send F hn hp hk d) (undo F hn hp hk d)
def gates (d : ℕ) : Circuit (wires F hn hp hk d) := codec (send F hn hp hk d) (undo F hn hp hk d)

theorem space (d : ℕ) : regWidth n p (2*κ) ≤ wires F hn hp hk d :=
  (Nat.le_add_right ..).trans (bridgeSpan (send F hn hp hk d) (undo F hn hp hk d))

theorem gates_run (d : ℕ) (x : Reg n p (2*κ)) :
    run (gates F hn hp hk d) (basisPad (wires F hn hp hk d) (reg x)) =
      basisPad (wires F hn hp hk d) (reg (relative (decode d) (2*κ) x)) := by
  have h := undo_run F hn hp hk d (relative (decode d) (2*κ) x)
  rw [Equiv.symm_apply_apply] at h
  rw [basisPad_eq (space F hn hp hk d),basisPad_eq (space F hn hp hk d)]
  exact codec_run (send_run F hn hp hk d x) h

end FourierSchur.MainHorner.Supplied

end
end

-- Main Horner Supplied Cost
section

/-! The supplied-matrix circuit has no Taylor loop. Its width plus gate
count in either direction is bounded by a fixed sixth power. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner.Supplied

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM SmallUniform
open SmallEraseTM (parameters)
open MainShear (Family span)
open ShearGatesBudget (parameter)
variable {n p κ d : ℕ} {τ : ℝ} {f u e r : ℕ → ℕ}
variable (F : Family τ)

theorem cap_gates (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) :
    wires F hn hp hk d + (gates F hn hp hk d).length ≤
      1600 * cap F hn (positive p κ d) := by
  let B := cap F hn (positive p κ d)
  have hs : (send F hn hp hk d).count ≤ 54 * B := by
    have h := cap_push (F:=F) (hn:=hn) (hw:=positive p κ d) (two_pos hk) (fit p κ d)
    have ha := h false
    have hb := h true
    rw [send,wrap_count]
    simp only [pushTriple,charge_c]
    unfold B
    omega
  have hu : (undo F hn hp hk d).count ≤ 54 * B := by
    have h := cap_pull (F:=F) (hn:=hn) (hw:=positive p κ d) (two_pos hk) (fit p κ d)
    have ha := h false
    have hb := h true
    rw [undo,wrap_count]
    simp only [pullTriple,charge_c]
    unfold B
    omega
  have h₁ : span n p ≤ B := cap_span (fits p κ d)
  have h₂ : span n (2*κ) ≤ B := cap_span (by unfold wide; omega)
  have h₃ : 3 ≤ B := cap_three
  have hr : regWidth n p (2*κ) ≤ 6*B := by unfold regWidth planeWidth size; omega
  have hc := codec_fee (send F hn hp hk d) (undo F hn hp hk d)
  apply (Nat.add_le_add_left hc _).trans
  change _ ≤ 1600*B
  unfold wires bridgeRoom
  omega

def fee := (1600:ℝ) * (30+F.K) * 2^6

theorem fee_pos : 0 < fee F := by
  have := F.pos
  unfold fee
  positivity

theorem charged (hτ : Rank.omega < τ) (hn : 0 < n) (hp : 0 < p)
    (hk : 2 ≤ κ) (hd : d ≤ p) :
    ((wires F hn hp hk d + (gates F hn hp hk d).length:ℕ):ℝ) ≤
      fee F * (n:ℝ)^τ * (parameter n p κ:ℝ)^6 := by
  have := F.pos
  have h : (wide p κ d:ℝ)+(Nat.clog 2 n:ℝ)+1 ≤ 2*(parameter n p κ:ℝ) := by
    exact_mod_cast (show wide p κ d + Nat.clog 2 n + 1 ≤ 2*parameter n p κ by
      unfold wide parameter; omega)
  apply (Nat.cast_le.mpr (cap_gates F hn hp hk d)).trans
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left (cap_estimate F hτ hn (positive p κ d))
    (Nat.cast_nonneg 1600)).trans
  calc
    _ ≤ (↑(1600:ℕ):ℝ) * ((30+F.K)*(n:ℝ)^τ*(2*(parameter n p κ:ℝ))^6) := by gcongr
    _ = _ := by unfold fee; push_cast; ring

theorem maps_print (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small r)
    (hn : ∀ i, 0 < f i) (h₁ : ∀ i, 0 < u i) (hk : ∀ i, 2 ≤ e i) :
    WordPrinted (fun i => send F (hn i) (h₁ i) (hk i) (r i)) ∧
    WordPrinted (fun i => undo F (hn i) (h₁ i) (hk i) (r i)) := by
  have hw : Small (fun i => wide (u i) (e i) (r i)) :=
    (((hp.add hd).add (Small.const 1)).add ((Small.const 2).mul hκ))
  have hs : ∀ i, 0 < wide (u i) (e i) (r i) := fun _ => positive ..
  have hq := nprod (fast_const 2) hκ.binary
  have h₂ : ∀ i, 0 < 2 * e i := fun i => two_pos (hk i)
  have h₃ : ∀ i, r i + 1 + 2*e i ≤ wide (u i) (e i) (r i) := fun _ => fit ..
  have A := pushMap_print F hf hw hq hd.binary hn hs h₂ h₃
  have B := pullMap_print F hf hw hq hd.binary hn hs h₂ h₃
  exact ⟨wrap_print hf hp.binary hw.binary hq hn h₁ hs h₂
      ((A false).comp ((A true).comp (A false))),
    wrap_print hf hp.binary hw.binary hq hn h₁ hs h₂
      ((B false).comp ((B true).comp (B false)))⟩

theorem gates_print (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small r)
    (hn : ∀ i, 0 < f i) (h₁ : ∀ i, 0 < u i) (hk : ∀ i, 2 ≤ e i) :
    Uniform parameters (fun i => wires F (hn i) (h₁ i) (hk i) (r i))
      (fun i => gates F (hn i) (h₁ i) (hk i) (r i)) := by
  obtain ⟨A,B⟩ := maps_print F hf hp hκ hd hn h₁ hk
  exact codec_print A.input A.output A.printed B.printed

theorem gates_binary (hf : Fast f) (hp : Fast u) (hκ : Fast e)
    (hd : Fast r) (hn : ∀ i, 0 < f i) (h₁ : ∀ i, 0 < u i) (hk : ∀ i, 2 ≤ e i)
    (hr : ∀ i, r i ≤ u i) :
    Uniform parameters (fun i => wires F (hn i) (h₁ i) (hk i) (r i))
      (fun i => gates F (hn i) (h₁ i) (hk i) (r i)) := by
  refine binary_grid
    (w:=fun i _ _ h k d => wires F (hn i) h k d)
    (fun i _ _ h k d => gates F (hn i) h k d)
    (fun i p κ h k d => reg_copies (hn i) p κ (send F (hn i) h k d) (undo F (hn i) h k d)) ?_
    hp hκ hd h₁ hk hr
  intro g a b c hg ha hb hc h k
  exact gates_print F (hf.comp hg) ha hb hc (fun i => hn (g i)) h k

end FourierSchur.MainHorner.Supplied

end
end

-- Main Horner Binary
section

/-! Generating the framed shear directly from binary word lengths. The output
contains a copy of each bit of the matrix. This pays for the unary loop
counter used by the Horner printer, including at one-bit precision. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner

open Model Model.Generation EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
open MainShear (Family incoming outgoing)
open MainCount (Driver)
open DigitalPulse.Edge.Binary (result)

variable {τ : ℝ} {a p κ : ℕ} {l f u e r : ℕ → ℕ}

theorem output_copy {n m : ℕ} (F : BinaryMap n m) (G : BinaryMap m n) :
    m ≤ (codec F G).length := by
  rw [codec,bridge_length _ G.pos]
  exact Nat.le_add_left _ _

theorem frame_capacity (ha : 2 ≤ a) (L p κ t b : ℕ) :
    p ≤ (frameGate ha L p κ t b).length := by
  unfold frameGate
  refine le_trans ?_ (output_copy
    (incoming ha p (BitCircuit.width (TensorCall.Header L)) (zerosWidth a κ t) b)
    (outgoing ha p (BitCircuit.width (TensorCall.Header L)) (zerosWidth a κ t) b))
  unfold MainShear.core
  rw [MainShear.control_eq]
  have h0 : 0 < a := by omega
  have hp : p ≤ result a p :=
    Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*(a*a))
  exact hp.trans ((Nat.le_add_left _ _).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _)))

theorem shear_capacity (F : Family τ) (D : Driver) (ha : 2 ≤ a)
    (hp : 0 < p) (hk : 2 ≤ κ) (L d : ℕ) :
    p ≤ (shear F D ha hp hk L d).length := by
  erw [shear,framed,MainTensor.frame_length]
  exact (frame_capacity ha L p κ (MainShearEnd.scratch D a κ)
    (MainShearEnd.extra F (dim_pos ha) hp hk d)).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (Nat.le_add_right _ _))

theorem shear_binary (F : Family τ) (D : Driver) (hL : Fast l) (hf : Fast f)
    (hp : Fast u) (hκ : Small e) (hd : Fast r)
    (ha : ∀ i, 2 ≤ f i) (h₁ : ∀ i, 0 < u i) (hk : ∀ i, 2 ≤ e i)
    (hv : ∀ i, LinearOccupationSort.bits (MainShearEnd.modes (f i)) ≤ e i+1)
    (hr : ∀ i, r i ≤ u i) :
    Uniform parameters (fun i => shearWidth F D (ha i) (h₁ i) (hk i) (l i) (r i))
      (fun i => shear F D (ha i) (h₁ i) (hk i) (l i) (r i)) := by
  refine binary_parameters
    (w:=fun i _ h d => shearWidth F D (ha i) h (hk i) (l i) d)
    (fun i _ h d => shear F D (ha i) h (hk i) (l i) d)
    (fun i _ h d => shear_capacity F D (ha i) h (hk i) (l i) d)
    ?_ hp hd h₁ hr
  intro g x y hg hx hy h
  exact shear_print F D (hL.comp hg) (hf.comp hg) hx (hκ.comp hg) hy
    (fun i => ha (g i)) h (fun i => hk (g i)) (fun i => hv (g i))

end FourierSchur.MainHorner

end
end

-- Main Horner Compact Binary
section

/-! Generating the framed shear directly from binary word lengths. The output
contains a copy of each bit of the matrix. This pays for the unary loop
counter used by the Horner printer, including at one-bit precision. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner.Compact

open Model Model.Generation EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
open MainCount (Driver)

variable {τ : ℝ} {a p κ : ℕ} {l f u e r : ℕ → ℕ}

theorem shear_capacity (F : MainSpace.Family τ) (D : Driver) (ha : 2 ≤ a)
    (hp : 0 < p) (hk : 2 ≤ κ) (L d : ℕ) :
    p ≤ (shear F D ha hp hk L d).length := by
  erw [shear,framed,MainTensor.frame_length]
  exact (frame_capacity ha L p κ (MainShearEnd.scratch D a κ)
    (MainShearEnd.Compact.extra F (dim_pos ha) hp hk d)).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (Nat.le_add_right _ _))

theorem shear_binary (F : MainSpace.Family τ) (D : Driver) (hL : Fast l) (hf : Fast f)
    (hp : Fast u) (hκ : Small e) (hd : Fast r)
    (ha : ∀ i, 2 ≤ f i) (h₁ : ∀ i, 0 < u i) (hk : ∀ i, 2 ≤ e i)
    (hv : ∀ i, LinearOccupationSort.bits (MainShearEnd.modes (f i)) ≤ e i+1)
    (hr : ∀ i, r i ≤ u i) :
    Uniform parameters (fun i => shearWidth F D (ha i) (h₁ i) (hk i) (l i) (r i))
      (fun i => shear F D (ha i) (h₁ i) (hk i) (l i) (r i)) := by
  refine binary_parameters
    (w:=fun i _ h d => shearWidth F D (ha i) h (hk i) (l i) d)
    (fun i _ h d => shear F D (ha i) h (hk i) (l i) d)
    (fun i _ h d => shear_capacity F D (ha i) h (hk i) (l i) d)
    ?_ hp hd h₁ hr
  intro g x y hg hx hy h
  exact shear_print F D (hL.comp hg) (hf.comp hg) hx (hκ.comp hg) hy
    (fun i => ha (g i)) h (fun i => hk (g i)) (fun i => hv (g i))

end FourierSchur.MainHorner.Compact

end
end

-- Main Tensor Algorithm
section

/-! The unsegmented circuit on every positive capacity up to the square of
the alphabet. It has one missing-call template and four uses of the actual
binary Fourier program, or a local bypass for a single letter. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open ElementarySize (IsPolynomial)
open scoped Classical
variable {a p d l q : ℕ} {τ : ℝ} (hτ : Rank.omega < τ)
variable {H L P E Q : ℕ → ℕ}

def algorithmWidth (l : ℕ) (ha : 2 ≤ a) (hp : 0 < p) (d q : ℕ) :=
  rowWidth (physical hτ) countDriver psRootExtra l ha hp d (12*q)

def algorithm (hl : 0 < l) (ha : 2 ≤ a) (hp : 0 < p) (d q : ℕ) :
    Circuit (algorithmWidth hτ l ha hp d q) :=
  row (physical hτ) countDriver psRoot hl ha hp d (12*q)

theorem algorithm_error (l : ℕ) (hq : 0 < q) :
    (multiplicity l:ℝ)*(1/((3*(12*q):ℕ):ℝ)) + 9/((12*q:ℕ):ℝ) ≤ 1/(q:ℝ) := by
  have hm : (multiplicity l:ℝ) ≤ 4 := by
    exact_mod_cast (show multiplicity l ≤ 4 by unfold multiplicity; split <;> decide)
  refine (add_le_add (mul_le_mul_of_nonneg_right hm
    (by positivity : 0 ≤ 1/((3*(12*q):ℕ):ℝ))) le_rfl).trans ?_
  push_cast
  field_simp <;> norm_num

theorem algorithm_8_1 (hl : 0 < l) (ha : 2 ≤ a) (hp : 0 < p) (d : ℕ)
    (ht : l ≤ a^2) (hq : 0 < q) :
    acts l p d ha (algorithm hτ hl ha hp d q) (1/(q:ℝ)) ∧
    (algorithm hτ hl ha hp d q).length =
      (row (physical hτ) countDriver omitted hl ha hp d (12*q)).length +
        multiplicity l * (psRoot (l,a,3*(12*q))).length := by
  have hh : 10 ≤ 12*q := by omega
  refine ⟨?_,row_exact (physical hτ) countDriver psRoot hl ha hp d hh⟩
  exact acts_mono (row_ok (physical hτ) countDriver (U:=psRoot) hl ha hp d ht hh
    (by positivity : 0 ≤ 1/((3*(12*q):ℕ):ℝ))
    (fun hi => psRoot_oracle _ _ _ hi ha (by omega))) (algorithm_error l hq)

theorem algorithm_8_1_generated (hL : Fast L) (hA : Fast H) (hP : Small P) (hD : Small E)
    (hQ : Fast Q) (hl : ∀ i, 0 < L i) (ha : ∀ i, 2 ≤ H i) (hp : ∀ i, 0 < P i) :
    Fast (fun i => algorithmWidth hτ (L i) (ha i) (hp i) (E i) (Q i)) ∧
    Uniform parameters (fun i => algorithmWidth hτ (L i) (ha i) (hp i) (E i) (Q i))
      (fun i => algorithm hτ (hl i) (ha i) (hp i) (E i) (Q i)) ∧
    Uniform parameters (fun i => algorithmWidth hτ (L i) (ha i) (hp i) (E i) (Q i))
      (fun i => dagger (algorithm hτ (hl i) (ha i) (hp i) (E i) (Q i))) := by
  have hq := nprod (fast_const 12) hQ
  have h := row_uniform (physical hτ) countDriver hL hA hP hD hq hl ha hp psRoot_uniform
  exact ⟨row_width_fast (physical hτ) countDriver (B:=psRootExtra)
    hL hA hP hD hq ha hp psRootExtra_fast,h,TMAdjoint.uniform_dagger h⟩

theorem algorithm_8_1_gates :
    ∃ G, IsPolynomial G ∧ ∀ {a p l d q : ℕ} (hl : 0 < l) (ha : 2 ≤ a) (hp : 0 < p),
      l ≤ a^2 → 0 < q → d ≤ p →
      ((algorithm hτ hl ha hp d q).length:ℝ) ≤
        (a:ℝ)^τ * (G (radix a p (12*q)):ℝ) +
          (multiplicity l:ℝ) * ((psRoot (l,a,3*(12*q))).length:ℝ) := by
  let F := physical hτ
  obtain ⟨P,hP,hs⟩ := F.shear_cost countDriver (dispatch_exponent hτ)
  refine ⟨fun r => localFee r + P r,local_poly.add hP,?_⟩
  intro a p l d q hl ha hp ht hq hd
  have h₁ : 1 ≤ (a:ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
  have h₂ := Real.rpow_le_rpow_of_exponent_le h₁ (min_le_left τ 3)
  have hc := row_charge F countDriver omitted hl ha hp ht (by omega : 10 ≤ 12*q) d
  have he : childFee omitted a (12*q) l = 0 := by simp [childFee,bare,omitted]
  rw [he,mul_zero,zero_add] at hc
  have hu := hs a p (cutoff a (12*q)) l d ha hp (cutoff_two a (12*q)) ht hd (modes_room _ _)
  have hb := hc.trans (add_le_add (local_fee_bound ha hτ ht p _) (hu.trans
    (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _))))
  rw [(algorithm_8_1 hτ hl ha hp d ht hq).2,Nat.cast_add,Nat.cast_mul]
  refine add_le_add ?_ le_rfl
  rw [Nat.cast_add,mul_add]
  exact (Nat.cast_le.mpr ((Nat.le_add_left ..).trans (Nat.le_add_right ..))).trans hb

end FourierSchur.MainTensor

end
end

-- Main Tensor Node
section

/-! Inserting the generated segment gate words into the node tariff. The
subtracted lengths are exactly those of the child programs, without their
widths, and every occurrence is charged even if requests coincide. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor
open Model SmallUniform
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open ElementarySize (IsPolynomial)
open SchurSlice (W)
open Recursion (Node segmentSize radius weight)
open RecursionNode (invoice residueCost)
open scoped Classical
variable {m w s R : ℕ} {p b X : ℝ} (F : Shears (2+p)) (D : MainCount.Driver)
variable {B : pvParameter → ℕ} (U : ∀ x : pvParameter, Circuit (W x.1+B x))

def generatedLength (x : pvParameter) : ℝ := (U x).length

def rowLength (s : ℕ) (z : ℕ × ℕ) : ℝ :=
  if ha : 2 ≤ z.1 then
    ((substitute F D (diagonal U) ha (by omega : 0 < fractionAt z.2 + 3)
      (fractionAt z.2) (target z.1 s z.2) s).length:ℝ)
  else 0

def outerLength (s : ℕ) (z : ℕ × ℕ) : ℝ :=
  if ha : 2 ≤ z.1 then
    ((substitute F D omitted ha (by omega : 0 < fractionAt z.2 + 3)
      (fractionAt z.2) (target z.1 s z.2) s).length:ℝ)
  else 0

theorem row_length_eq (s : ℕ) (z : ℕ × ℕ) (ha : 2 ≤ z.1) :
    rowLength F D U s z = outerLength F D s z +
      ((keys z.1 s z.2).map (generatedLength U)).sum := by
  rw [rowLength, dif_pos ha, outerLength, dif_pos ha, lengths, Nat.cast_list_sum,
    List.map_map]
  rfl

def generatedBill (w s : ℕ) (calls tensors : List (ℕ × ℕ)) : ℝ :=
  ((calls.map (fun c => (c.1,min w c.1,c.2))).map (generatedLength U)).sum +
    (tensors.map (rowLength F D U s)).sum

theorem row_list_eq (s : ℕ) (tensors : List (ℕ × ℕ))
    (ha : ∀ z ∈ tensors, 2 ≤ z.1) :
    (tensors.map (rowLength F D U s)).sum = (tensors.map (outerLength F D s)).sum +
      ((tensors.flatMap (fun z => keys z.1 s z.2)).map (generatedLength U)).sum := by
  induction tensors with
  | nil => simp
  | cons z zs ih =>
    rw [List.map_cons,List.sum_cons,row_length_eq F D U s z (ha z (.head _)),
      ih (fun a h => ha a (.tail _ h)),List.flatMap_cons,List.map_append,
      List.sum_append,List.map_cons,List.sum_cons]
    ring

theorem bill_eq (w s : ℕ) (calls tensors : List (ℕ × ℕ)) (ha : ∀ z ∈ tensors, 2 ≤ z.1) :
    generatedBill F D U w s calls tensors = (tensors.map (outerLength F D s)).sum +
      ((dispatch w s calls tensors).map (generatedLength U)).sum := by
  rw [generatedBill,row_list_eq F D U s tensors ha,dispatch,List.map_append,List.sum_append]
  ring

theorem map_le_total {α : Type} {f g : α → ℝ} (l : List α) (h : ∀ z ∈ l, f z ≤ g z) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons z zs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    exact add_le_add (h z (.head _)) (ih (fun a ha => h a (.tail _ ha)))

theorem residue_charge (hτ : Rank.omega < 2+p) :
    ∃ G, IsPolynomial G ∧ ∀ {s R : ℕ} {b : ℝ}, 0 < s → (G R:ℝ) ≤ b →
      ∀ z : ℕ × ℕ, 2 ≤ z.1 → Nat.clog 2 z.1 ≤ R → z.2 ≤ R →
        outerLength F D s z ≤ residueCost p s z.1 * b := by
  obtain ⟨G,hG,h⟩ := outside_cost F D hτ
  refine ⟨fun r => 2 * G r, (ElementarySize.const 2).mul hG, ?_⟩
  intro s R b hs hb z ha hm hr
  rw [outerLength,dif_pos ha,residueCost,(RecursionNode.segment_cover _ _).1,
    Nat.cast_add,Nat.cast_one]
  have he := h ha s hm hr
  rw [max_eq_right (show 1 ≤ s from hs)] at he
  push_cast at hb
  refine he.trans ?_
  calc
    _ ≤ (2 * (((z.1^2/s:ℕ):ℝ)+1)) * ((z.1:ℝ)^(2+p) * (G R:ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [Nat.cast_nonneg (α:=ℝ) (z.1^2/s)]
    _ = (((z.1^2/s:ℕ):ℝ)+1) * (z.1:ℝ)^(2+p) * (2 * (G R:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

theorem dispatch_children (Y : Node m w b) (X : ℝ) (g : ℕ → ℕ → ℝ)
    {calls tensors : List (ℕ × ℕ)}
    (hc : List.ofFn Y.d = calls.map Prod.fst) (ht : List.ofFn Y.a = tensors.map Prod.fst)
    (hg : ∀ z ∈ dispatch w (segmentSize (radius m w) X) calls tensors,
      generatedLength U z ≤ g z.1 z.2.1) :
    ((dispatch w (segmentSize (radius m w) X) calls tensors).map (generatedLength U)).sum
      ≤ Y.children X g := by
  have he := RecursionNode.child_equation Y X g hc ht
  rw [← dispatch_shape _ _ (Recursion.size_pos _ _) calls tensors,invoice,
    List.map_map] at he
  exact (map_le_total (α:=FourierSchur.Uniform.Instance) (f:=generatedLength U) _ (g:=(fun i : ℕ × ℕ => g i.1 i.2) ∘ dimensions) hg).trans_eq he

theorem node_bill (hτ : Rank.omega < 2+p) :
    ∃ G, IsPolynomial G ∧
    ∀ {B : pvParameter → ℕ} (U : ∀ x : pvParameter, Circuit (W x.1+B x))
      {m w R : ℕ} {b X : ℝ} (Y : Node m w b),
      (G R:ℝ) ≤ b → ∀ {calls tensors : List (ℕ × ℕ)},
      List.ofFn Y.d = calls.map Prod.fst → List.ofFn Y.a = tensors.map Prod.fst →
      (∀ z ∈ tensors, 2 ≤ z.1 ∧ Nat.clog 2 z.1 ≤ R ∧ z.2 ≤ R) →
      ∀ (g : ℕ → ℕ → ℝ),
      (∀ z ∈ dispatch w (segmentSize (radius m w) X) calls tensors,
        generatedLength U z ≤ g z.1 z.2.1) →
      m * b + generatedBill F D U w (segmentSize (radius m w) X) calls tensors ≤
        Y.work p X + Y.children X g := by
  obtain ⟨G,hG,h⟩ := residue_charge F D hτ
  refine ⟨G,hG,?_⟩
  intro B U m w R b X Y hb calls tensors hc ht ha g hg
  rw [bill_eq F D U _ _ calls tensors (fun z hz => (ha z hz).1),
    ← add_assoc, RecursionNode.work_equation Y p X ht]
  refine add_le_add (add_le_add le_rfl ?_) (dispatch_children U Y X g hc ht hg)
  let s := segmentSize (radius m w) X
  have eq (l : List (ℕ × ℕ)) :
      ((l.map Prod.fst).map (residueCost p s)).sum * b =
        (l.map (fun z => residueCost p s z.1 * b)).sum := by
    induction l with
    | nil => simp
    | cons z zs ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,add_mul,ih,List.map_cons,List.sum_cons]
  rw [eq tensors]
  refine map_le_total _ (fun z hz => ?_)
  have hv := ha z hz
  exact h (Recursion.size_pos _ _) hb z hv.1 hv.2.1 hv.2.2

end FourierSchur.MainTensor

end
end

-- Main Tensor Lemma33
section

/-! Lemma 3.3 with the actual matrix-controlled tensor program. The gate
identity counts every unrestricted Fourier call. A second statement records
the uniform precision sufficient for replacing those four circuits. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open ElementarySize (IsPolynomial)
open SmallEraseTM (parameters)
open ShearEndEncoder (threshold)
open SchurSlice (W)
variable {τ : ℝ} (hτ : Rank.omega < τ) {L l a p d : ℕ}

theorem lemma_3_3 (A c : ℝ) :
    ∃ G, IsPolynomial G ∧ ∀ {L l a p d : ℕ} (hl : 0 < l) (ha : 2 ≤ a) (hp : 0 < p),
      1 ≤ L → l ≤ a^2 → (a:ℝ) ≤ Real.exp (c * L) → (p:ℝ) ≤ (L:ℝ)^c → d ≤ p →
      let q := demand A L
      let T := algorithm hτ hl ha hp d q
      let u := (psRoot (l,a,3*(12*q))).length
      acts l p d ha T (Real.exp (-A*L)) ∧
      T.length = (row (physical hτ) countDriver omitted hl ha hp d (12*q)).length +
        multiplicity l * u ∧
      (T.length:ℝ) ≤ (a:ℝ)^τ * (G L:ℝ) + (multiplicity l:ℝ)*u ∧
      Real.exp (-((rate A:ℝ)+6)*L) ≤ 1/((3*(12*q):ℕ):ℝ) := by
  obtain ⟨P,hP,h⟩ := algorithm_8_1_gates hτ
  let C := ⌈threshold 1 1⌉₊ + 3
  refine ⟨fun r => P (rowBudget A c C r),?_,?_⟩
  · obtain ⟨Q,hQ⟩ := hP
    simp only [← hQ]
    exact SmallCost.compose_poly Q (rowBudget_poly A c C)
  intro L l a p d hl ha hp hL ht he hb hd
  have hq := demand_pos A L
  obtain ⟨hu,hv⟩ := algorithm_8_1 hτ hl ha hp d ht hq
  refine ⟨acts_mono hu (demand_error _ _),hv,?_,demand_child A hL⟩
  have hr : radix a p (12*demand A L) ≤ rowBudget A c C L :=
    rowBudget_le A C hL he hb
  exact (h hl ha hp ht hq hd).trans (add_le_add (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (poly_monotone hP hr)) (by positivity)) le_rfl)

theorem lemma_3_3_replace {B : pvParameter → ℕ}
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (A : ℝ)
    (hL : 1 ≤ L) (hl : 0 < l) (ha : 2 ≤ a) (hp : 0 < p) (d : ℕ) (ht : l ≤ a^2)
    (hu : 2 ≤ l → pvShort l a (U (l,a,3*(12*demand A L))) (Real.exp (-((rate A:ℝ)+6)*L))) :
    let q := demand A L
    let T := row (physical hτ) countDriver U hl ha hp d (12*q)
    acts l p d ha T (Real.exp (-A*L)) ∧
      T.length = (row (physical hτ) countDriver omitted hl ha hp d (12*q)).length +
        multiplicity l * (U (l,a,3*(12*q))).length := by
  have hq := demand_pos A L
  have hh : 10 ≤ 12*demand A L := by omega
  refine ⟨?_,row_exact (physical hτ) countDriver U hl ha hp d hh⟩
  have hc := row_ok (physical hτ) countDriver (U:=U) hl ha hp d ht hh (Real.exp_pos _).le hu
  refine acts_mono hc (le_trans ?_ (demand_error A L))
  exact (add_le_add (mul_le_mul_of_nonneg_left (demand_child A hL)
    (Nat.cast_nonneg _)) le_rfl).trans (algorithm_error l hq)

theorem lemma_3_3_generated {H K P E R : ℕ → ℕ} (A : ℝ)
    (hL : Fast K) (hA : Fast H) (hP : Small P) (hD : Small E) (hR : Small R)
    (hl : ∀ i, 0 < K i) (ha : ∀ i, 2 ≤ H i) (hp : ∀ i, 0 < P i) :
    let w := fun i => algorithmWidth hτ (K i) (ha i) (hp i) (E i) (demand A (R i))
    let T := fun i => algorithm hτ (hl i) (ha i) (hp i) (E i) (demand A (R i))
    Fast w ∧ Uniform parameters w T ∧ Uniform parameters w (fun i => dagger (T i)) :=
  algorithm_8_1_generated hτ hL hA hP hD (demand_fast A hR) hl ha hp

end FourierSchur.MainTensor

end
end

-- Main Tensor Standalone
section

/-! Explicit workspace and length of the standalone generated implementation
for arbitrary interval sizes, with no Fourier-family assumptions. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor
open Model SmallUniform
open RecursionNode (tensorCalls invoice segmentList fourierList)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open ElementarySize (IsPolynomial const)
open scoped Classical
variable {a s v R : ℕ} {τ : ℝ} (hτ : Rank.omega < τ)

theorem installed_width :
    ∃ G, IsPolynomial G ∧ ∀ {a v R : ℕ} (ha : 2 ≤ a) (s : ℕ),
      Nat.clog 2 a ≤ R → v ≤ R →
      (installedWidth hτ ha (by omega : 0 < fractionAt v+3) (fractionAt v) s v:ℝ)
        ≤ (a:ℝ)^τ * (G R:ℝ) := by
  obtain ⟨P,hP,h⟩ := calibrated_width (physical hτ) countDriver (dispatch_exponent hτ)
  refine ⟨fun r => 8*rootSpaceFee r + P r,((const 8).mul rootSpaceFee_poly).add hP,?_⟩
  intro a v R ha s hm hr
  have hw := h (B:=psRootExtra) (v:=v) ha s hm hr (fun _ hi => child_space hm hr hi)
  have h₁ : (1:ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have h₂ : (a:ℝ)^2 ≤ (a:ℝ)^τ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num; linarith [Rank.two_le_omega])
  have h₃ := Real.rpow_le_rpow_of_exponent_le h₁ (min_le_left τ 3)
  refine hw.trans ?_
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) (rootSpaceFee R)),
    mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α:=ℝ) (P R))]

theorem installed_gates :
    ∃ P G, IsPolynomial P ∧ IsPolynomial G ∧ ∀ {a v R : ℕ} (ha : 2 ≤ a) (s : ℕ),
      Nat.clog 2 a ≤ R → v ≤ R →
      ((installed hτ ha (by omega : 0 < fractionAt v+3) (fractionAt v) s v).length:ℝ) ≤
        (((a^2/max 1 s:ℕ):ℝ)+2) * ((a:ℝ)^τ * (P R:ℝ)) +
          4 * (a:ℝ)^2 * (first a s:ℝ)^3 * (G R:ℝ) := by
  obtain ⟨P,hP,h⟩ := outside_cost (physical hτ) countDriver (dispatch_exponent hτ)
  obtain ⟨G,hG,hf⟩ := root_gate
  refine ⟨P,G,hP,hG,?_⟩
  intro a v R ha s hm hr
  have h₁ : (1:ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have h₂ := Real.rpow_le_rpow_of_exponent_le h₁ (min_le_left τ 3)
  unfold installed
  erw [substitute_exact _ _ _ ha _ _ (target_large a s v) s]
  refine add_le_add ((h ha s hm hr).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _)) (by positivity))) ?_
  apply segment_invoice (Nat.cast_nonneg _)
  intro i hi
  have ht := child_range hi
  exact_mod_cast hf s ht.1 ht.2.2 hm hr

end FourierSchur.MainTensor

end
end

-- Main Tensor Binary Power
section

/-! The exponent used in the segment size is rounded once, independently
of the binary input. This avoids having to evaluate real powers on a TM.
The rounded parameter retains the contractive tariff on the actual keys. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainTensor
open Model SmallUniform EffectiveLibraryBits A2TM
open SchurSlice (W)
open ElementarySize (IsPolynomial)
open Recursion (radius segmentSize weight overhead)
variable {p : ℝ} {b m w : ℕ}

variable (F : Shears (2+p)) (D : MainCount.Driver)

theorem paid_node (hτ : Rank.omega < 2+p) :
    ∃ G, IsPolynomial G ∧
    ∀ {B : pvParameter → ℕ} (U : ∀ x : pvParameter, Circuit (W x.1+B x))
      {m w R b : ℕ} (Y : Recursion.Node m w b),
      2 ≤ m → 1 ≤ w → 2 ≤ b → G R ≤ b → ∀ {calls tensors : List (ℕ × ℕ)},
      List.ofFn Y.d = calls.map Prod.fst → List.ofFn Y.a = tensors.map Prod.fst →
      (∀ z ∈ tensors, 2 ≤ z.1 ∧ Nat.clog 2 z.1 ≤ R ∧ z.2 ≤ R) →
      let s := binarySegment m w (compression p b)
      (∀ z ∈ dispatch w s calls tensors,
        generatedLength U z ≤ allowance p b z.1 z.2.1) →
      (m:ℝ) * b + generatedBill F D U w s calls tensors ≤ allowance p b m w := by
  have hp : 0 < p := by linarith [Rank.two_le_omega]
  obtain ⟨G,hG,h⟩ := node_bill F D hτ
  refine ⟨G,hG,?_⟩
  intro B U m w R b Y hm hw hb hb' calls tensors hc ht ha
  rw [binary_segment_eq]
  intro s hz
  exact (h U (X:=(compression p b:ℝ)) Y (Nat.cast_le.mpr hb') hc ht ha
    (allowance p b) hz).trans (fixed_step Y hp hm hw hb)

end FourierSchur.MainTensor

end
end

-- Main Tensor Paid
section

/-! The polynomial is selected before the child programs, the input, and
all depth labels. One larger tariff suffices for the generated words. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainTensor
open Model SmallUniform
open EffectiveLibraryBits
open ElementarySize (IsPolynomial)
open SchurSlice (W)
open Recursion (Node)
variable {p : ℝ} (F : Shears (2+p)) (D : MainCount.Driver)

theorem paid_polynomial (hτ : Rank.omega < 2+p) :
    ∃ P : Polynomial ℕ, ∀ k,
      Fast (tariff P k) ∧ IsPolynomial (fun L => 16 * (tariff P k L)^ratePower p) ∧
      ∀ {B : pvParameter → ℕ} (U : ∀ x : pvParameter, Circuit (W x.1+B x))
        {m w L : ℕ} (Y : Node m w ((L:ℝ)^k)),
        2 ≤ m → 1 ≤ w → ∀ {calls tensors : List (ℕ × ℕ)},
        List.ofFn Y.d = calls.map Prod.fst → List.ofFn Y.a = tensors.map Prod.fst →
        (∀ z ∈ tensors, 2 ≤ z.1 ∧ Nat.clog 2 z.1 ≤ L ∧ z.2 ≤ depthBits L m) →
        let b := tariff P k L
        let s := binarySegment m w (compression p b)
        (∀ z ∈ dispatch w s calls tensors,
          generatedLength U z ≤ allowance p b z.1 z.2.1) →
        (m:ℝ) * (L:ℝ)^k + generatedBill F D U w s calls tensors ≤ allowance p b m w := by
  obtain ⟨G,⟨P,hP⟩,h⟩ := paid_node F D hτ
  refine ⟨P,fun k => ⟨tariff_fast P k,allowance_poly p P k,?_⟩⟩
  intro B U m w L Y hm hw calls tensors hc ht ha b s hg
  obtain ⟨hb,hl,hp⟩ := tariff_facts P k L
  have he : G (totalBits L) ≤ b := by rw [← hP]; exact hp
  refine (add_le_add (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m)) le_rfl).trans ?_
  refine h U (enlarge Y hl) hm hw hb he hc ht ?_ hg
  intro z hz
  obtain ⟨hz₁,hz₂,hz₃⟩ := ha z hz
  exact ⟨hz₁,hz₂.trans (Nat.le_add_right ..),hz₃.trans (depthBits_le _ _)⟩

end FourierSchur.MainTensor

end
end

-- Main Swap Wide Sparse
section

/-! A full recursive encoding with the true native slot circuitry.
Every input with polylogarithmic radius uses only concrete ordinary
gates. No swap hypothesis or wider layer oracle is required. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical
open EffectiveLibraryBits
open PulseSlot.Variable.Physical.Digit.Unified (Generated)
open FourierSchur.Uniform (Instance)
open RowCircuitGenerator (clock valid width eps entries machine)
open TransformReduction (Machine data)
open RecursionNode (digitalTolerance)
open RowEncoding (Lock names markers)
open Recursion (radius weight)
open SmallUniform (targetCost)
variable {V T : Machine} {k t K H L : ℕ}

def blank : Library := fun _ _ _ => False

def low (k L : ℕ) (R : ℝ) := R ≤ (((L^2)^k:ℕ):ℝ)

theorem sparse_enough (h : Ratio.Works V k t K) (ht : 2 ≤ t)
    (hk : K ≤ H) (hm : minimum ≤ H) :
    Enough V (fun _ => blank) t H 0 0 (low k) := by
  intro L hl hh R hr
  refine ⟨?_,fun _ _ _ f => False.elim f⟩
  intro M D hp he ha hb hr'
  have hd : 0 < D := by
    by_contra! h
    have hz : D = 0 := by omega
    rw [hz,show (0:ℕ)^2=0 by decide] at ha
    omega
  have hN : 1 ≤ L := by omega
  refine ⟨(L^2)^t,digitalTolerance L,le_rfl,
    prepare ((hm.trans hh).trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) L))
      (Nat.one_le_pow _ _ hN) ht le_rfl (Real.exp_pos _).le le_rfl ?_⟩
  intro u j hu hm' hj hj'
  have hbound : u ≤ D*(L^2)^k := by
    have hf := (div_le_iff₀ (by positivity : (0:ℝ) < D)).mp
      ((le_max_right _ _).trans (hr'.trans hr))
    rw [mul_comm] at hf
    exact hm'.trans (by exact_mod_cast hf)
  have hsize := (Nat.cast_le.mpr hm').trans he
  have hw := (h L (hk.trans hh) _ _ _ hu hj hj' hsize hb hbound).1
  obtain ⟨act,g,hg,hf,hi⟩ :=
    Ratio.ordinary h (hk.trans hh) hu hj hj' hsize hb hbound blank
  have pay : ∃ g ≤ u*((L^2)^t), ∃ l : List ℕ,
      Billed blank (V (Direct.rawKey L u j D)).2 g l ∧
      Billed blank (dagger (V (Direct.rawKey L u j D)).2) g l ∧
      squares l ≤ u*((L^2)^t) ∧ ∀ b ∈ l, (b:ℝ) ≤ max 1 ((u:ℝ)/D)*((L^2)^t:ℕ) :=
    ⟨g,hg,[],hf,hi,Nat.zero_le _,fun _ hx => False.elim (List.not_mem_nil hx)⟩
  exact ⟨pay,(L^2)^t,Ticket.slot ⟨(Nat.le_add_right _ _).trans
    ((Nat.le_add_right _ _).trans hw),pay,act⟩⟩

def Computation (V T : Machine) (H e : ℕ) (J c : ℝ) (x : Instance) :=
  let L := clock H x
  let Q := GateBounds.narrow Main.data x.1 x.2.1
  ∃ (ts : RowCircuitGenerator.Ticket → List ℕ) (a : ℕ) (U : Circuit (Q.wires+a)) (j : ℕ),
    (∀ z ∈ (entries H x).vals, Actual V T blank L e z (ts z)) ∧
    (RowEncoding.names H x true).Perm (markers H x) ∧ (RowEncoding.names H x true).reverse = RowEncoding.names H x false ∧
    Billed (Extended (Lock T)) U (2*x.1+j) (RowEncoding.names H x true) ∧
    Billed (Extended (Lock T)) (dagger U) (2*x.1+j) (RowEncoding.names H x false) ∧
    U.length = j + (RowCircuitGenerator.machine H (data T) x).length ∧
    x.1 ≤ U.length ∧ (U.length:ℝ) ≤ targetCost (fun n _ => (n:ℝ)) J c x ∧
    ∀ y z, Q.valid y z → ‖y‖ = 1 →
      ‖Model.run U (clean Q.wires a y) - clean Q.wires a z‖ ≤ eps x ∧
      ‖Model.run (dagger U) (clean Q.wires a z) - clean Q.wires a y‖ ≤ eps x

theorem bounded_radius (k : ℕ) :
    ∃ (V T : Machine) (t H e : ℕ) (J c : ℝ), Generated V ∧
      Fast (fun q => (T q).1) ∧ (∀ q, (T q).1 = room V e q) ∧
      Layer V T t H e ∧ 0 < J ∧ 0 < c ∧
      ∀ x : Instance, valid x → low k (clock H x) (radius x.1 (width x)) →
        Computation V T H e J c x := by
  obtain ⟨V,t,K,hg,ht,hslot⟩ := Ratio.build k
  obtain ⟨N,e,T,hw,he,h⟩ := binary_width V ht
  let H := max N (max K minimum)
  have h' : Layer V T t H e := fun L hl => h L ((le_max_left ..).trans hl)
  have hs := sparse_enough (H:=H) hslot ht
    ((le_max_left ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨J,c,hJ,hc,hf⟩ := transform h' le_rfl hs
  refine ⟨V,T,t,H,e,J,c,hg,hw hg.1,he,h',hJ,hc,?_⟩
  intro x hx hr
  obtain ⟨ts,a,U,j,_,_,ha,hp,hd,hb,hi,hlen,_,_,_,_,hn,hu,act⟩ := hf x hx hr
  rw [(RowCircuitGenerator.cap hx).2.2.1] at hn
  have eq : weight 0 = (fun n _ : ℕ => (n:ℝ)) := by
    funext n m
    simp [weight]
  rw [eq] at hu
  exact ⟨ts,a,U,j,ha,hp,hd,hb,hi,hlen,hn,hu,act⟩

end FourierSchur.MainSwap.Wide

end
end

-- Main Physical Unified
section

/-! The slot program is fixed before taking either traversal or the local
reduction. Its library still indexes the physical payload by both capacities
and by the clock. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical
open Model QueryPhysical OriginalAlphabet
open PulseSlot.Variable.Physical.Digit
open PulseSlot.Variable.Physical.Digit.Unified
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open TransformReduction (Machine)
open EffectiveLibraryBits (Fast)
variable {V T : Machine} {G R : Polynomial ℕ} {t K e : ℕ}
variable {lib : ℕ → ℕ → ℕ → Library}

theorem exact_pool.all (hp : exact_pool V lib G R t K) : access V lib t K := by
  intro N hN M D hM hD hm hd
  obtain ⟨hg,hr,ready⟩ := hp N hN
  exact ⟨G.eval N,R.eval N,_,hg,hr,ready M D hM hD hm hd⟩

theorem from_pool (hp : exact_pool V lib G R t K) (ht : 2 ≤ t)
    (hl : InteractionLayerNext.Layer61 V T t K e) :
    whole V T lib K e ∧ at_node V T lib K e :=
  ⟨both_modes hp.all hl,node_here hp.all hl (direct_bounds ht hp.hardware)⟩

theorem tensor_network {τ : ℝ} (hτ : Rank.omega < τ) :
    let cpu := MainTensor.compactSource hτ
    let market := poolWith (engine:=cpu) 1 10 growthRate
    ∃ (V T : Machine) (G R : Polynomial ℕ) (t K e : ℕ),
      2 ≤ t ∧ InteractionLayerNext.Printed V ∧ exact_pool V market G R t K ∧
      Fast (fun q => (T q).1) ∧ InteractionLayerNext.Layer61 V T t K e ∧
      InteractionLayerNext.Rows52 V T t K e ∧ execution V T K e ∧
      (∀ A B : ℝ, 0 < A → rows_run V T t K e A B) ∧
      whole V T market K e ∧ at_node V T market K e := by
  intro cpu market
  obtain ⟨V,T,G,R,t,K,e,ht,hv,hp,hf,hl,hr,hx,hs⟩ := installed_tensor hτ
  exact ⟨V,T,G,R,t,K,e,ht,hv,hp,hf,hl,hr,hx,hs,from_pool hp ht hl⟩

end FourierSchur.MainPhysical

end
end

-- Exterior Flow Widen Tariff
section

/-! Translate a polynomial bill on an exponential precision parameter
to the reciprocal-accuracy tariff used by Corollary I.2. -/
set_option autoImplicit false
set_option maxHeartbeats 1240000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Pad
open Model (Circuit dagger_cost)
open Control (place_length)
open SmallUniform (widen_length sendBits transferPrefix_length)
open ExteriorMask (Family)
open MainSwap (precision)
variable {b t c p q K n : ℕ} {τ : ℝ} {F : Circuit n}

theorem use_length (p q K b : ℕ) (F : Circuit n) :
    (useWide p q K b F).length = F.length + 2*(count p q+1) := by
  erw [useWide,List.length_append,List.length_append,dagger_cost,place_length,
    widen_length,front,load,sendBits,transferPrefix_length]
  omega

def tariff (c : ℕ) (P : Polynomial ℕ) := P + Polynomial.C (8*c) * Polynomial.X + 8

theorem issue_length {V : Family} {P : Polynomial ℕ} (hτ : 0 ≤ τ) (hb : 1 ≤ b)
    (h : ((V b (2*t)).2.length:ℝ) ≤ (b:ℝ)^τ * (P.eval t:ℕ)) (p c : ℕ) :
    ((issue V c b t p).2.length:ℝ) ≤ (b:ℝ)^τ * ((tariff c P).eval t:ℕ) := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hm : 2*(count p (c*(2*t))+1) ≤ 8*c*t+8 := by
    unfold count
    have he : 8*c*t = 4*(c*(2*t)) := by ring
    omega
  change ((useWide p (c*(2*t)) (b^2) b (V b (2*t)).2).length:ℝ) ≤ _
  rw [use_length,Nat.cast_add,tariff,Polynomial.eval_add,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_ofNat,
    Nat.add_assoc,Nat.cast_add,mul_add ((b:ℝ)^τ)]
  exact add_le_add h ((Nat.cast_le.mpr hm).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (Real.one_le_rpow hb' hτ)))

def exponent (b q : ℕ) := Nat.clog 2 (max b q)

theorem range (hb : 2 ≤ b) (hq : 3 ≤ q) :
    1 ≤ exponent b q ∧ (b:ℝ) ≤ Real.exp (exponent b q) ∧
      Real.exp (-(exponent b q:ℝ)) ≤ 1/(q:ℝ) := by
  have he : max b q ≤ 2^exponent b q :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
  have hv : ((max b q:ℕ):ℝ) ≤ Real.exp (exponent b q) := by
    have h₂ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    rw [← mul_one (exponent b q:ℝ),Real.exp_nat_mul]
    exact (show ((max b q:ℕ):ℝ) ≤ 2^exponent b q by exact_mod_cast he).trans
      (pow_le_pow_left₀ (by norm_num) h₂ _)
  refine ⟨?_,(Nat.cast_le.mpr (le_max_left b q)).trans hv,?_⟩
  · by_contra! h
    rw [show exponent b q = 0 by omega,pow_zero] at he
    omega
  · rw [Real.exp_neg,one_div]
    exact inv_anti₀ (by positivity) ((Nat.cast_le.mpr (le_max_right b q)).trans hv)

theorem level_log (hb : 2 ≤ b) (hq : 3 ≤ q) :
    (exponent b q:ℝ) ≤ (2/Real.log 2) * Real.log ((b:ℝ)*q) := by
  have hx : (2:ℝ) ≤ ((max b q:ℕ):ℝ) := by exact_mod_cast hb.trans (le_max_left ..)
  have hm : max b q ≤ b*q :=
    max_le (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_left _ (by omega))
  have hh := SmallQFT.clog_real hx
  rw [Nat.ceil_natCast] at hh
  have hz := Real.log_le_log (by linarith : (0:ℝ) < ((max b q:ℕ):ℝ))
    (show ((max b q:ℕ):ℝ) ≤ b*q by exact_mod_cast hm)
  rw [div_mul_eq_mul_div,le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
  exact hh.trans (mul_le_mul_of_nonneg_left hz (by norm_num))

theorem logarithmic (P : Polynomial ℕ) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ b q : ℕ, 2 ≤ b → 3 ≤ q →
        ((P.eval (exponent b q):ℕ):ℝ) ≤ C * Real.log ((b:ℝ)*q)^d := by
  obtain ⟨k,d,h⟩ := SmallQFT.eval_power P
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(k+1:ℝ)*(2/Real.log 2)^d,d,by positivity,?_⟩
  intro b q hb hq
  have hh : ((P.eval (exponent b q):ℕ):ℝ) ≤ ((k*exponent b q^d:ℕ):ℝ) :=
    Nat.cast_le.mpr (h _ (range hb hq).1)
  rw [Nat.cast_mul,Nat.cast_pow] at hh
  rw [mul_assoc,← mul_pow]
  exact hh.trans (mul_le_mul (by linarith) (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (level_log hb hq) _) (by positivity) (by positivity))

end FourierSchur.ExteriorFlow.Exchange.Pad

end
end
