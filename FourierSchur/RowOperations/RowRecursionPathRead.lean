import FourierSchur.Interactions.PriceChecked
import FourierSchur.RowOperations.RowCutBound
import FourierSchur.RowOperations.RowRecursionSplitLength
import FourierSchur.QueryCircuits.QueryKeyBase
import FourierSchur.QueryCircuits.QueryKeyCost
import FourierSchur.SchurTransform.RefinementCircuit
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.HarmonicAnalysis.HaarGramBound
import FourierSchur.TensorPowers.ControlledTransform
import FourierSchur.Interactions.LayoutReady
import FourierSchur.Interactions.QueryCapacity
import FourierSchur.SchurTransform.LabelConversion
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.Interactions.ApproximateDesigns
import FourierSchur.Hecke.PhaseCorrection

-- Row Recursion Path Read
section

/-! Algorithm 5.2, lines 5–7. Extract both paths and the length from
the four coordinate fields of the genuine Fourier output packet. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPath
open Model BitCircuit RoutingCircuit CutWidthProjection
open AppendRoute (Digit Reg path paths encoded size digit_val)
open RowRecursionSplit (unitPrice moveDigit readPrice read_length)
open HeckeEncoding (Labels)
open CutRatioDelete (row row_lt)
open RectWire (Packet pkt)
variable {M N d v k : ℕ}

abbrev Item (M N d v : ℕ) := {q : Inputs M d v // q.1.val ≤ N}

def frame (i : Item M N d v) : Packet N :=
  pkt (AppendPort.resize i.val i.property).val

def clock (i : Item M N d v) := i.val.1

def compact (i : Item M N d v) := paths M i.val.2.val

def field (i : Item M N d v) (j : Fin N) (z : Fin 4) :=
  (frame i).data (finProdFinEquiv (j,z)).succ

def rowIndex (b : Bool) : Fin 4 := if b then 2 else 0

def colIndex (b : Bool) : Fin 4 := if b then 3 else 1

theorem row_field (i : Item M N d v) (b : Bool) (j : Fin N) (hj : j.val < (clock i).val) :
    (field i j (rowIndex b)).val = row i.val.2.val b ⟨j.val,hj⟩ := by
  have h := FourierCode.record (FourierCode.pairs (AppendPort.resize i.val i.property).val)
    j (rowIndex b) hj
  refine h.trans ?_
  cases b <;> rfl

theorem col_field (i : Item M N d v) (b : Bool) (j : Fin N) (hj : j.val < (clock i).val) :
    (field i j (colIndex b)).val =
    (Tableaux.col ((PathMarginals.turn b i.val.2.val).2.1.val.symm ⟨j.val,hj⟩)).val := by
  have h := FourierCode.record (FourierCode.pairs (AppendPort.resize i.val i.property).val)
    j (colIndex b) hj
  refine h.trans ?_
  cases b <;> rfl

theorem field_pad (i : Item M N d v) (j : Fin N) (hj : (clock i).val ≤ j.val) (z : Fin 4) :
    field i j z = 0 :=
  FourierCode.padding (FourierCode.pairs (AppendPort.resize i.val i.property).val) j z hj

theorem path_at (hc : d ≤ 2*M) (p : Labels k d) (b : Bool) (j : Fin M) (hj : j.val < k) :
    (path M p b j).val = row p b ⟨j.val,hj⟩ + 1 := by
  rw [path,encoded,dif_pos hj]
  exact digit_val ((row_lt _ _ _).trans_le hc)

theorem path_pad (p : Labels k d) (b : Bool) (j : Fin M) (hj : k ≤ j.val) :
    path M p b j = 0 := by
  rw [path,encoded,dif_neg (not_lt.mpr hj)]

theorem path_pos (hc : d ≤ 2*M) (p : Labels k d) (b : Bool) (j : Fin M) :
    0 < path M p b j ↔ j.val < k := by
  by_cases hj : j.val < k
  · rw [Fin.lt_def,Fin.val_zero,path_at hc p b j hj]
    exact iff_of_true (Nat.succ_pos _) hj
  · simp [path_pad p b j (le_of_not_gt hj),hj]

def castCost (M : ℕ) := Nat.clog 2 (M+1)*2 + (7*Nat.clog 2 (M+1)+9)

theorem cast_clock {X D : Type} [Encoding D] {s : X → D}
    {x : X → Fin (N+1)} {y : X → Fin (M+1)} (h : From s x 0)
    (e : ∀ i, (x i).val = (y i).val) : From s y (castCost M) := by
  have z := h.map (TensorRows.cast (N+1) (Nat.clog 2 (M+1)))
  simp only [Nat.zero_add,e] at z
  exact RowRecursionSplit.of_vectors (Nat.succ_pos _) z

def readFee (M : ℕ) := castCost M + (M*unitPrice M + M*unitPrice M)

theorem extract_one (hc : d ≤ 2*M) (b : Bool) :
    From (fun i : Item M N d v => (clock i,frame i))
      (fun i => path M i.val.2.val b) (M*unitPrice M) := by
  apply From.tab
  intro j
  let a := fun i : Item M N d v => (clock i,frame i)
  have h := From.self a
  by_cases hj : j.val < N
  · let t : Fin N := ⟨j.val,hj⟩
    have hx : From a (fun i => field i t (rowIndex b)) 0 :=
      (h.snd.map (LabelConversion.unpack_cost_zero _ _)).get
        (finProdFinEquiv (t,rowIndex b)).succ
    have he (i : Item M N d v) (hi : j.val < (clock i).val) :
        (field i t (rowIndex b)).val+1 = (path M i.val.2.val b j).val+0 := by
      rw [row_field i b t hi,path_at hc i.val.2.val b j hi,Nat.add_zero]
    exact moveDigit (by omega) (Nat.succ_pos _) le_rfl h.fst hx (LabelRankBits.const a true)
      j 1 0 1 0 (fun i hi _ => he i hi) (fun i hi _ => he i hi)
      (fun i hi => congrArg Fin.val (path_pad _ _ _ hi))
  · have he (i : Item M N d v) : path M i.val.2.val b j = 0 :=
      path_pad _ _ _ (i.property.trans (le_of_not_gt hj))
    simp only [he]
    exact (LabelRankBits.const a (0 : Digit M)).weaken
      (by have : 0 < (size M+1)^2 := by positivity
          unfold unitPrice
          omega)

theorem extract (hc : d ≤ 2*M) :
    From (frame (M:=M) (N:=N) (d:=d) (v:=v)) compact (readFee M) := by
  have h := From.self (frame (M:=M) (N:=N) (d:=d) (v:=v))
  have k : From (frame (M:=M) (N:=N) (d:=d) (v:=v)) clock (castCost M) :=
    cast_clock ((h.map (LabelConversion.unpack_cost_zero _ _)).get 0) (fun _ => rfl)
  exact (k.pair h).trans ((extract_one hc false).pair (extract_one hc true))

theorem recover_clock (hc : d ≤ 2*M) :
    From (compact (M:=M) (N:=N) (d:=d) (v:=v)) clock (readPrice M) := by
  have recov : From (fun i : Item M N d v => path M i.val.2.val false) clock
      (readPrice M) := read_length (fun i => path_pos hc i.val.2.val false)
  have a := From.self (compact (M:=M) (N:=N) (d:=d) (v:=v))
  simpa only [Nat.zero_add] using a.fst.trans recov

end FourierSchur.RowRecursionPath

end
end

-- Discrete Gaussian Error Shift
section

/-! A rational perturbation of π is allowed at the level of the Taylor
argument. Hence no lower bound on a nonzero Taylor coefficient is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.DiscreteGaussianError
open Grid GridGaussian GridWindow MeasureTheory Finset Polynomial
open scoped Real

def Safe (c : ℕ) (q : ℝ) : Prop := π ≤ q ∧ q - π ≤ 2 * tolerance (2*c+16)

theorem perturbation (c : ℕ) {q : ℝ} (hq : Safe c q) :
    4 * (budget (c+4) 0 : ℝ) * (q / π - 1) ≤ tolerance (c+4+2) := by
  have h : (budget (c+4) 0 : ℝ) ≤ 12 * (2:ℝ)^c := by
    have hl : (c:ℝ) + 1 ≤ (2:ℝ)^c := by
      exact_mod_cast (show c+1 ≤ 2^c from Nat.lt_two_pow_self)
    unfold budget
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) c]
  have hr : q / π - 1 ≤ 2 * tolerance (2*c+16) := by
    rw [div_sub_one Real.pi_pos.ne']
    exact (div_le_self (sub_nonneg.mpr hq.1) (by linarith [Real.two_le_pi])).trans hq.2
  have ht := tolerance_pos (2*c+16)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num)) hr
    (sub_nonneg.mpr ((one_le_div Real.pi_pos).mpr hq.1)) (by positivity)).trans ?_
  unfold tolerance
  rw [show 2*c+16 = c+(c+4+2)+10 by omega,pow_add,pow_add]
  field_simp
  norm_num

theorem exponent_budget (c : ℕ) {q x : ℝ} (hq : Safe c q)
    (hx : x^2 ≤ 8 * (budget (c+4) 0:ℝ)) :
    let y := √(q / π) * x
    x^2 ≤ y^2 ∧ y^2 ≤ 10 * (budget (c+4) 0 : ℝ) ∧
      (y^2 - x^2)/2 ≤ tolerance (c+4+2) := by
  intro y
  have h := (one_le_div Real.pi_pos).mpr hq.1
  have he : y^2 = q/π * x^2 := by
    unfold y
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hd : (y^2 - x^2)/2 ≤ tolerance (c+4+2) := by
    refine le_trans ?_ (perturbation c hq)
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr h)]
  have hb : 1 ≤ (budget (c+4) 0:ℝ) :=
    by exact_mod_cast (show 1 ≤ budget (c+4) 0 by unfold budget; omega)
  refine ⟨?_,by linarith [tolerance_le_one (c+4+2)],hd⟩
  rw [he]
  exact le_mul_of_one_le_left (sq_nonneg _) h

theorem envelope_shift {x y d : ℝ} (hl : x^2 ≤ y^2) (hu : (y^2 - x^2)/2 ≤ d) :
    ‖envelope x - envelope y‖ ≤ d * ‖envelope x‖ ∧ ‖envelope y‖ ≤ ‖envelope x‖ := by
  have h := Real.exp_le_exp.mpr (show -y^2/2 ≤ -x^2/2 by linarith)
  have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((x^2-y^2)/2))
    (Real.exp_pos (-x^2/2)).le
  rw [← Real.exp_add,show -x^2/2+(x^2-y^2)/2 = -y^2/2 by ring] at hm
  unfold envelope
  rw [← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr h),abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
  exact ⟨by linarith only [hm,mul_le_mul_of_nonneg_left hu (Real.exp_pos (-x^2/2)).le],h⟩

def truncated (c : ℕ) (q x : ℝ) : ℂ :=
  (linePolynomial (c+4)).eval ((√(q/π) * x:ℝ):ℂ)

theorem shifted_relative (c : ℕ) {q x : ℝ} (hq : Safe c q)
    (hx : x^2 ≤ 8 * (budget (c+4) 0:ℝ)) :
    ‖gaussian x - truncated c q x‖ ≤ 3 * tolerance (c+4+2) * ‖gaussian x‖ := by
  obtain ⟨hl,hu,hd⟩ := exponent_budget c hq hx
  obtain ⟨ha,hb⟩ := envelope_shift hl hd
  rw [truncated,gaussian,linePolynomial,eval_mul,eval_C,mul_comm,← div_eq_mul_inv,
    ← sub_div,norm_div,norm_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (envelope (√(q/π) * x)) _).trans ?_
  have hp := (tolerance_pos (c+4+2)).le
  have ht := (envelope_error (c+4) 0 hu).trans (mul_le_mul_of_nonneg_left hb hp)
  linarith only [ha,ht,mul_nonneg hp (norm_nonneg (envelope x))]

end FourierSchur.DiscreteGaussianError

end
end

-- Discrete Gaussian Error Support
section

/-! The entire retained support is representable in c + O(log c)
signed bits. A sign extension preserves the signed label exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.DiscreteGaussianError
open Grid GridGaussian Model BinaryQFT NandCompiler

def extra (c : ℕ) := min (c/2) (Nat.clog 2 (4*(c+1)))
def width (c : ℕ) := c + 2 * extra c

theorem width_le (c : ℕ) : width c ≤ 2*c := by unfold width extra; omega

theorem budget_pow (c : ℕ) (hc : 4 ≤ c) :
    budget (c+4) 0 ≤ 2^(4*extra c - 2) := by
  unfold extra budget
  rcases min_choice (c/2) (Nat.clog 2 (4*(c+1))) with h|h
  · rw [h]
    refine le_trans (b:=2^(c+1)) ?_ (Nat.pow_le_pow_right (by decide) (by omega))
    clear h
    induction c, hc using Nat.le_induction with
    | base => decide
    | succ c _ ih =>
      rw [pow_succ]
      omega
  · rw [h]
    let k := Nat.clog 2 (4*(c+1))
    have hp : 0 < k := Nat.clog_pos (by decide) (by omega)
    have hk : 4*(c+1) ≤ 2^k := Nat.le_pow_clog (by decide) _
    refine le_trans (b:=2^(k+1)) ?_ (Nat.pow_le_pow_right (by decide) (by unfold k at *; omega))
    rw [pow_succ]
    omega

theorem radius_width (c : ℕ) (hc : 4 ≤ c) : radius c ≤ 2^(width c - 1) := by
  have hp : 0 < extra c := lt_min (by omega) (Nat.clog_pos (by decide) (by omega))
  rw [← Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)]
  refine (radius_nat c (by omega)).2.trans ?_
  refine (Nat.mul_le_mul_left _ (budget_pow c hc)).trans_eq ?_
  rw [← pow_add, ← pow_mul]
  congr 1
  unfold width
  omega

theorem support (c : ℕ) (hc : 4 ≤ c) (t : ℤ) (ht : Within c t) :
    -(2:ℤ)^(width c - 1) ≤ t ∧ t < (2:ℤ)^(width c - 1) := by
  have hr : (radius c : ℤ) ≤ 2^(width c - 1) := by exact_mod_cast radius_width c hc
  exact ⟨(neg_le_neg hr).trans ht.1,ht.2.trans_le hr⟩

theorem constant_number (l : ℕ) (z : Bool) :
    (number (fun _ : Fin l => z) : ℤ) = ((2:ℤ)^l - 1) * z.toNat := by
  induction l with
  | zero => simp [number]
  | succ l ih =>
    rw [number_cons]
    push_cast
    rw [ih,pow_succ]
    ring

def signExtend {w : ℕ} (x : Bits (w+1)) (l : ℕ) :=
  join x (fun _ : Fin l => x (Fin.last w))

theorem sign_extension {w : ℕ} (x : Bits (w+1)) (l : ℕ) :
    signed (label (w+1+l) (signExtend x l)) = signed (label (w+1) x) := by
  cases l with
  | zero =>
    have he : signExtend x 0 = x := by
      funext i
      have h : left (w+1) 0 i = i := Fin.ext rfl
      exact (congrArg (signExtend x 0) h.symm).trans (join_left x _ i)
    rw [he]
  | succ l =>
    let z := x (Fin.last w)
    have he : signExtend x (l+1) (Fin.last (w+1+l)) = z := by
      have hi : right (w+1) (l+1) (Fin.last l) = Fin.last (w+1+l) := Fin.ext rfl
      rw [← hi,signExtend,join_right]
    have hn : number (signExtend x (l+1)) =
        number x + 2^(w+1) * number (fun _ : Fin (l+1) => z) :=
      MPSCoordinates.number_pair x (fun _ : Fin (l+1) => z)
    change signed (label (w+1+l+1) (signExtend x (l+1))) = _
    rw [signed_label (p:=w+1+l),signed_label x,he,hn]
    push_cast
    rw [constant_number, pow_add (2:ℤ) (w+1+l) 1, pow_add (2:ℤ) (w+1) l,pow_succ (2:ℤ) l]
    unfold z
    ring

theorem signed_bits_inj (n : ℕ) :
    Function.Injective (fun i : Bits n => signed (label n i)) := by
  intro x y h
  apply (label n).injective
  simpa only [signed_cast] using congrArg (fun z : ℤ => (z : ZMod (2^n))) h

theorem sign_image {w l : ℕ} (y : Bits (w+1+l))
    (hy : -(2:ℤ)^w ≤ signed (label _ y) ∧ signed (label _ y) < (2:ℤ)^w) :
    ∃ x : Bits (w+1), signExtend x l = y := by
  have hn : Even ((2:ℕ)^(w+1)) := by rw [pow_succ]; exact even_two.mul_left _
  have hm : signed (label _ y) ∈ Finset.univ.image (signed (N:=2^(w+1))) := by
    rw [signed_image hn, Finset.mem_Ico,
      show (2:ℕ)^(w+1)/2 = 2^w by rw [pow_succ]; omega]
    push_cast
    exact hy
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
  refine ⟨(label (w+1)).symm j, signed_bits_inj _ ?_⟩
  change signed (label _ (signExtend _ _)) = signed (label _ y)
  rw [sign_extension,Equiv.apply_symm_apply,hj]

theorem sign_supported {c w l : ℕ} (hc : 4 ≤ c) (hw : width c = w+1)
    (y : Bits (w+1+l)) (hy : Within c (signed (label _ y))) :
    ∃ x : Bits (w+1), signExtend x l = y := by
  have ht := support c hc _ hy
  rw [hw,Nat.add_sub_cancel] at ht
  exact sign_image y ht

end FourierSchur.DiscreteGaussianError

end
end

-- Row Recursion Price Budget
section

/-! A common linear rescaling of the accuracy parameter supplies the
thresholds and gives explicit polynomial powers in the bounds of (5.4). -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RowRecursionPrice
open QueryPulseThreshold (threshold base digits)
open QueryPhysical (squares Priced Proposition71)
variable {L M u s w H p G N r e g : ℕ} {δ C A : ℝ} {lib : QueryPhysical.Library}

def factor (A C : ℝ) (r : ℕ) := threshold A 1 r + ⌈C+1⌉₊ + 1

theorem rescale (h : Input L M u s w) (A C : ℝ) (r : ℕ) :
    let N := factor A C r * L
    L ≤ N ∧ (C+1)*L ≤ N ∧ threshold A 1 r ≤ N := by
  dsimp only
  have hu := h.scale
  have hf : 1 ≤ factor A C r := by unfold factor; omega
  have he : C+1 ≤ (factor A C r : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold factor; omega))
  refine ⟨Nat.le_mul_of_pos_left _ hf,?_,?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  · exact le_trans (by unfold factor; omega : threshold A 1 r ≤ factor A C r)
      (Nat.le_mul_of_pos_right _ (by omega))

theorem polynomial (h : Input L M u s w) (ha : ((s*w:ℕ):ℝ) ≤ Real.exp (C*L))
    (hn : (C+1)*L ≤ N) (hN : threshold A 1 r ≤ N) (hH : H ≤ N^e) :
    allowance M H ≤ M * N^(5+e) := by
  have hc : C * L ≤ (C+1)*L := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hm : (M:ℝ) ≤ Real.exp (1*N) := by
    rw [one_mul]
    exact (scale_ok h ha).2.1.trans (Real.exp_le_exp.mpr (hc.trans hn))
  have hh : 32 ≤ N^3 := (by decide : 32 ≤ 4^3).trans (Nat.pow_le_pow_left (base hN).1 3)
  unfold allowance
  apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right M hh) (digits hN hm).1) hH).trans_eq
  rw [pow_add]
  ring

/-- Bounds on compiled slot occurrences, without counting the recursive
calls or the surrounding reindexing circuits. -/
theorem tensor_budget (h : Input L M u s w) (ha : ((s*w:ℕ):ℝ) ≤ Real.exp (C*L))
    (hn : (C+1)*L ≤ N) (hN : threshold A 1 r ≤ N) (hH : H ≤ N^e) (hG : G ≤ N^g)
    {ts : List Table} (ht : List.Forall₂ (TableOK H) (changes L M u s w) ts)
    (l : List (Ticket lib p (s+w) G δ)) (hl : l.map Ticket.key = ledger (changes L M u s w) ts) :
    l.length ≤ M*N^(5+e) ∧
    (l.map Ticket.ordinary).sum ≤ M*N^(5+e+g) ∧
    squares (l.flatMap Ticket.calls) ≤ M*N^(5+e+g) ∧
    (∀ b ∈ l.flatMap Ticket.calls, (b:ℝ) ≤ max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^g) ∧
    (l.map Ticket.aux).sum ≤ M*N^(5+e+g) ∧
    (∀ R, Priced lib R → (l.map fun a => a.code.length).sum ≤ M*N^(5+e+g)*(1+R)) := by
  have hp := polynomial h ha hn hN hH
  have hu : allowance M H*G ≤ M*N^(5+e+g) :=
    (Nat.mul_le_mul hp hG).trans_eq (by rw [pow_add N (5+e) g,mul_assoc])
  obtain ⟨hl',hw,_⟩ := all_slots h ht
  rw [← hl,List.length_map] at hl'
  rw [← hl] at hw
  obtain ⟨hg,hb,hs,hx,hc⟩ := eq_5_4 h ht l hl
  refine ⟨hl'.trans (hw.trans hp),hg.trans hu,hb.trans hu,?_,hx.trans hu,
    fun R hR => (hc R hR).trans (Nat.mul_le_mul_right _ hu)⟩
  intro b hb
  exact (hs b hb).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hG) (by positivity))

end FourierSchur.RowRecursionPrice

end
end

-- Half Overlap
section

/-! # Algorithm 5.3. Comparing the large-alphabet state to the expanded smaller state -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open scoped Classical
namespace FourierSchur.HalfOverlap
open Matrix InitCoherent InitHalving InitDecay InitPromise
open InitLaunch (Domain)
open HalfRoute (Ix)
open HeckeEncoding (Labels)

variable {M k r d j v b : ℕ} {L t : ℝ}

def image (M : ℕ) (h : r ≤ d) (t : ℝ) : Matrix (Ix M d) (Inputs M r) ℂ :=
  blockDiagonal' fun i : Length M => InitHalving.block (k:=i.val) h t

def expanded (M : ℕ) (h : r ≤ j) (hd : j ≤ d) (t : ℝ) :
    Matrix (Ix M d) (Inputs M r) ℂ :=
  blockDiagonal' fun i : Length M => InitHalving.B (k:=i.val) h hd t

theorem image_iso (M : ℕ) (h : r ≤ d) (ht : 0 < t) :
    (image M h t)ᴴ * image M h t = 1 :=
  iso (fun i : Length M => InitHalving.block (k:=i.val) h t)
    (fun i => block_iso i.val h ht)

theorem expanded_iso (M : ℕ) (h : r ≤ j) (hd : j ≤ d) (ht : 0 < t) :
    (expanded M h hd t)ᴴ * expanded M h hd t = 1 :=
  iso (fun i : Length M => B (k:=i.val) h hd t)
    (fun i => B_iso i.val h hd ht)

theorem gram_halving (M : ℕ) (h : r ≤ j) (ht : 0 < t) :
    (image M (h.trans (show j ≤ 2*j by omega)) t)ᴴ *
      expanded M h (show j ≤ 2*j by omega) t =
      Matrix.diagonal (fun p => (amplitude M r j t p : ℂ)) := by
  let hd : j ≤ 2*j := by omega
  apply gram (fun i : Length M => InitHalving.block (k:=i.val) (h.trans hd) t)
    (fun i => B (k:=i.val) h hd t) (fun i => scale (k:=i.val) r hd t)
  intro i
  have he := overlap i.val h hd ht
  rw [A,forward_block] at he
  exact he

theorem loss (M : ℕ) (hb : 1 ≤ b) (hj : 0 < j)
    (hr : r + Encoding.up r b ≤ j) (hl : 0 < L) :
    let D := image M (show r ≤ 2*j by omega) (parameter b j L) -
      expanded M (show r ≤ j by omega) (show j ≤ 2*j by omega) (parameter b j L)
    ‖D.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤ 2 * (M * Real.exp (-2*Real.pi*L^2)) := by
  let h : r ≤ j := by omega
  let hd : j ≤ 2*j := by omega
  have ht := zero_lt_one.trans (greater hb hj hl)
  exact InitNorm.estimate (image_iso M (h.trans hd) ht) (expanded_iso M h hd ht)
    (c:=amplitude M r j (parameter b j L)) (gram_halving M h ht)
    (δ:=M * Real.exp (-2*Real.pi*L^2)) (by positivity)
    (amplitude_lower M hb hj hr hl)

open AlphabetMask (Pair)
variable {X : Type} [AddCommMonoid X] [Module ℂ X]

theorem adjoint_sum (h : j ≤ d) (a : Pair k j → ℂ) (ket : Pair k d → X) :
    (∑ y, ((keep h)ᴴ *ᵥ a) y • ket y) = ∑ x, a x • ket (pair h x) := by
  simp only [Matrix.mulVec,dotProduct,keep,conjTranspose_apply,submatrix_apply,
    Matrix.one_apply,id_eq,apply_ite star,star_one,star_zero,ite_mul,one_mul,
    zero_mul,Finset.sum_smul,ite_smul,zero_smul]
  rw [Finset.sum_comm]
  simp

theorem expanded_sum (h : r ≤ j) (hd : j ≤ d) (a : Inputs M r → ℂ)
    (ket : Ix M d → X) (t : ℝ) :
    (∑ y, (expanded M h hd t *ᵥ a) y • ket y) =
      ∑ z, (image M h t *ᵥ a) z • ket (HalfRoute.extend hd z) := by
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  simp only [expanded,image,Coherent.block_action]
  let β := fun z => a ⟨i,z⟩
  change (∑ y, (B h hd t *ᵥ β) y • ket ⟨i,y⟩) =
    ∑ z, (InitHalving.block h t *ᵥ β) z • ket ⟨i,pair hd z⟩
  rw [B,forward_block,← Matrix.mulVec_mulVec]
  exact adjoint_sum hd _ (fun y => ket ⟨i,y⟩)

end FourierSchur.HalfOverlap

end
end

-- Haar Truncation
section

/-! # Weighted polynomial estimates on the initial seed state in H.3 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar Finset
open scoped Classical

variable {g r k l m : ℕ}

structure Monomial (g r : ℕ) where
  b : ℕ
  c : ℕ
  n : ℕ
  P : OpenProduct b c g r n
  A : Numerical g r
  B : Numerical g r

def Monomial.degree (p : Monomial g r) := p.b + p.c

theorem Monomial.positive (p : Monomial g r) : 0 < p.degree := by
  cases h : p.P.plan.first with
  | inl i => exact Nat.add_pos_left (Nat.zero_lt_of_lt i.isLt) _
  | inr i => exact Nat.add_pos_right _ (Nat.zero_lt_of_lt i.isLt)

def Monomial.weight (p : Monomial g r) (R : ℝ) := R^p.degree * (g:ℝ)^p.n

variable [NeZero g] [NeZero r]

structure Regime (m : ℕ) (D : Design (g*r)) (ψ : States k l g r) : Prop where
  hm : 1 ≤ m
  hs : 4*m ≤ g*r
  hk : k ≤ (g*r)*r
  hl : l ≤ (g*r)*r
  design : ∃ L a C : ℝ, 0 ≤ L ∧ Real.log ((g*r:ℕ):ℝ) ≤ a * L ∧ 32*a ≤ C ∧
    D.Good (4*m) (Real.exp (-(C*m*L)))
  unit : ‖ψ‖ = 1

variable {ι : Type*} [Fintype ι]
  {D : Design (g*r)} {ψ : States k l g r}

theorem Regime.term (h : Regime m D ψ) (p : Monomial g r) (hd : p.degree ≤ m+1) :
    ‖p.P.E p.A p.B D ψ‖ ≤ Real.sqrt (2 * ((g*r:ℕ):ℝ)) * p.weight (radius m) ∧
    ‖p.P.trace p.A p.B D ψ‖ ≤ 2 * ((g*r:ℕ):ℝ) * p.weight (radius m) := by
  obtain ⟨L,a,C,hL,hlog,hC,hD⟩ := h.design
  exact p.P.initial_weight p.A p.B D ψ p.positive h.hm h.hs hd le_rfl le_rfl h.hk h.hl
    hL hlog hC hD h.unit

def polyMass (P : ι → Monomial g r) (z : ι → ℂ) (R : ℝ) : ℝ :=
  ∑ i, ‖z i‖ * (P i).weight R

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

omit [NeZero g] [NeZero r] in
theorem polynomial_general (P : ι → Monomial g r) (z : ι → ℂ)
    (f : ι → H) (C : ℝ) (h : ∀ i, ‖f i‖ ≤ C * (P i).weight (radius m)) :
    ‖∑ i, z i • f i‖ ≤ C * polyMass P z (radius m) := by
  rw [polyMass,mul_sum]
  refine (norm_sum_le univ (fun i => z i • f i)).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

omit [NeZero g] [NeZero r] in
theorem truncate_general (P : ι → Monomial g r) (z : ι → ℂ)
    (f : ι → H) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, ‖f i‖ ≤ C * (P i).weight (radius m))
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hR : radius m ≤ ρ) :
    ρ^m * ‖(∑ i, z i • f i) -
      (∑ i, if (P i).degree ≤ m then z i • f i else 0)‖ ≤
      C * polyMass P z (ρ^2) := by
  have hρ' : 0 ≤ ρ := le_trans zero_le_one hρ
  rw [← sum_sub_distrib,polyMass,mul_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le univ
    (fun i => z i • f i - (if (P i).degree ≤ m then z i • f i else 0))) (pow_nonneg hρ' m)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : (P i).degree ≤ m
  · rw [if_pos hi,sub_self,norm_zero,mul_zero]
    unfold Monomial.weight
    positivity
  rw [if_neg hi,sub_zero,norm_smul]
  have hw : ρ^m * (P i).weight (radius m) ≤ (P i).weight (ρ^2) := by
    unfold Monomial.weight
    rw [← mul_assoc,← pow_mul,mul_comm 2,pow_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [pow_two]
    exact mul_le_mul (pow_le_pow_right₀ hρ (Nat.le_of_lt (Nat.lt_of_not_ge hi)))
      (pow_le_pow_left₀ (by unfold radius; positivity) hR _)
      (by unfold radius; positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)) (by positivity)).trans ?_
  rw [mul_left_comm _ ‖z i‖,mul_left_comm (ρ^m),mul_left_comm ‖z i‖]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (norm_nonneg _)) hC

theorem polynomial_trace (h : Regime m D ψ) (P : ι → Monomial g r) (z : ι → ℂ)
    (hd : ∀ i, (P i).degree ≤ m+1) :
    ‖∑ i, z i • (P i).P.trace (P i).A (P i).B D ψ‖ ≤
      2 * ((g*r:ℕ):ℝ) * polyMass P z (radius m) := by
  exact polynomial_general P z (fun i => (P i).P.trace (P i).A (P i).B D ψ)
    _ (fun i => (h.term _ (hd i)).2)

theorem truncate_defect (h : Regime m D ψ) (P : ι → Monomial g r) (z : ι → ℂ)
    (hd : ∀ i, (P i).degree ≤ m+1)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hR : radius m ≤ ρ) :
    ρ^m * ‖(∑ i, z i • (P i).P.E (P i).A (P i).B D ψ) -
      (∑ i, if (P i).degree ≤ m then z i • (P i).P.E (P i).A (P i).B D ψ else 0)‖ ≤
      Real.sqrt (2 * ((g*r:ℕ):ℝ)) * polyMass P z (ρ^2) := by
  exact truncate_general P z (fun i => (P i).P.E (P i).A (P i).B D ψ)
    _ (Real.sqrt_nonneg _) (fun i => (h.term _ (hd i)).1) hρ hR

end FourierSchur.HaarLoops

end
end

-- Query Narrow Guard
section

/-! At a cut, every future block is either underneath a present block
or outside every present block. No loss in the ceiling is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.QueryNarrow
open Finset QuerySegmentsParents QuerySegmentsTemplate QuerySegmentsStatic
open QueryCutLevel QueryCut QuerySegmentsAncestry QueryFlow MixedConnection
open QueryCutTemplate (Matches)
open QueryCapacity (Wire)
variable {S : Type} [Fintype S] [DecidableEq S] {n d w : ℕ} {e : Fin n ≃ S}
  {o : S → Bool} {A B : Finset S} {xs ys : Row S d} {rs : List (Row S d)}
  {v : Space S (Fin d)} {W : HilbertConnection.Op (Space S (Fin d))}

def Guard (e : Fin n ≃ S) (w : ℕ) (rs : List (Row S d)) (v : Space S (Fin d)) :=
  ∀ xs ∈ rs, ∀ A, Used xs A → v ∈ localWord e A d w

def Protects (e : Fin n ≃ S) (o : S → Bool) (w : ℕ) (xs : Row S d)
    (W : HilbertConnection.Op (Space S (Fin d))) :=
  ∀ B, (∀ z ∈ xs, Safe o B z) → ∀ v ∈ localWord e B d w, W v ∈ localWord e B d w

theorem row_protects (e : Fin n ≃ S) (w : ℕ) {zs : List (Wire S (Fin d))}
    {h : ℝ} {E : Finset S} {I : Finset (Fin d)} {sizes : Finset ℕ}
    (hm : List.Forall₂ (Matches o h) xs zs)
    (hx : QueryCapacity.Batch o h E I sizes zs) :
    Protects e o w xs (zs.map Prod.snd).prod := by
  obtain ⟨X,hX,hf⟩ := signal hm hx
  intro B hb v hv
  refine stable (wave_invariant hX ?_) hv
  intro t
  rw [hf]
  exact safe_row e hb h t w

theorem guard_step (hx : Regular o xs) (hr : Later (xs::rs))
    (hp : Protects e o w xs W) (hg : Guard e w (xs::rs) v) :
    Guard e w rs (W v) := by
  intro ys hy B hb
  by_cases he : ∃ A, Used xs A ∧ B ⊆ A
  · obtain ⟨A,ha,hba⟩ := he
    exact descendant hba (hp A (safe_self e hx ha) _ (hg xs (by simp) A ha))
  refine hp B ?_ _ (hg ys (List.mem_cons_of_mem _ hy) _ hb)
  intro z hz A ha
  have hu : Used xs A := ⟨z,hz,ha⟩
  have ht := follows ((List.pairwise_cons.mp hr).1 ys hy) hb hu
  exact ⟨solid hx hu,.inr (ht.resolve_right (fun h => he ⟨A,hu,h⟩)).symm⟩

theorem guard_sector (hg : Guard e w (xs::rs) v) :
    ∃ u : Sector (sector e xs w), embed e (sector e xs w) u = v := by
  obtain ⟨u,rfl⟩ := physical_surjective e d v
  have hu : u ∈ sector e xs w := by
    apply TransportBlocks.mem_family.mpr
    intro a
    exact (image_iff e).mp (hg xs (by simp) a.val (used_iff.mpr ⟨a,rfl⟩))
  exact ⟨chart _ ⟨u,hu⟩,by rw [embed_eq,coord_chart]⟩

end FourierSchur.QueryNarrow

end
end

-- Query Segments Session
section

/-!
# Common physical query budget for an entire retained phase script

The only timing tables required are those actually constructed for each
position in the script. Inverse and conjugate positions use the same
slot budget as forward positions.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open scoped Classical
namespace FourierSchur.QuerySegmentsSession
open PrefixCoordinates TwoGroupsCoherent QuerySegmentsLayer QuerySegmentsRows
open QuerySegmentsFlags QuerySegmentsTargets QuerySegmentsBank QueryPhysical Model
open PhaseLogCalls QueryPulseThreshold QueryPulse

abbrev Layers (J : Type) (k d w L r : ℕ) (A : ℝ) :=
  List (Layer J k d w (QuerySegmentsLayer.bits L 2 r (A+6) (1+1)))

variable {k d w L r n M D G R t : ℕ} {A δ : ℝ} {lib : Library}
  {X J : Type} [Fintype J] [Nonempty J] [Nonempty (Fin d)]
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

def Priced (X : Type) (M D L r t : ℕ) (A : ℝ) (ys : Layers J k d w L r A) : Prop :=
  ∃ b f, b ≤ L^t ∧ f ≤ M*L^t ∧ ∀ y ∈ ys, Wired P X (callBits L (A+6) 1 r) M D b f y

def WellFormed (X : Type) (D L r : ℕ) (A : ℝ) (ys : Layers J k d w L r A) : Prop :=
  ys.length ≤ L^6 ∧ (∀ y ∈ ys, Allowed D y.s) ∧ (∀ y ∈ ys, Valid P X L 2 r (A+6) (1+1) y)

def Admissible {m : ℕ} (ys : Query → List (Layer J k d w m))
    (q : Query) (v : X → J → Full k d) :=
  k ≤ w ∨ Width (ys q) v

theorem run (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hk : 0 < k) (hkM : k ≤ M) (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (h : J → ℝ) (hh : ∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r)
    (hB : Bank lib (callBits L (A+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+6) 1 r * L)) (ht : 2 ≤ t)
    (hG : G ≤ L^t) (hR : R ≤ L^t) (hP : RealEncoding P)
    (l : List Query) (hl : Inside (-1) l) :
    ∃ ys : Query → Layers J k d w L r A,
      (∀ q ∈ l, WellFormed P X D L r A (ys q)) ∧
      ((∀ q ∈ l, Priced P X M D L r t A (ys q)) →
        ∀ v : X → J → Full k d, normalized P v →
          Ready h (family k d) (Admissible ys) l v →
          TwoWay (fun x => pack P (v x))
            (fun x => pack P (fun j => op k d (PhaseLogCalls.run (family k d)
              (l.map (PhaseLogRetained.scale (-(h j))))) (v x j)))
            (l.length * (M * L^(pulseDegree (A+6) 1 r + 4*t + 18)))
            (l.length * Real.exp (-A*L))) := by
  have build (q : Query) (hq : q ∈ l) :
      ∃ zs : Layers J k d w L r A, WellFormed P X D L r A zs ∧
        (Priced P X M D L r t A zs → ∀ v : X → J → Full k d, normalized P v →
        Admissible (fun _ => zs) q v →
        TwoWay (fun x => pack P (v x)) (fun x => pack P
          (fun j => op k d (family k d (branch h q j).parameter) (v x j)))
          (M * L^(pulseDegree (A+6) 1 r + 4*t + 18)) (Real.exp (-A*L))) := by
    obtain ⟨zs,hn,ha,hv,_,hw'⟩ := query (X := X) P hA le_rfl hL hk hkM
      (by simpa using hM) hMD hw (by simpa using hD)
      (fun j => (branch h q j).parameter) (scaled hh (hl q hq)) hB hδ ht hG hR
    refine ⟨zs,⟨hn,ha,hv⟩,?_⟩
    rintro ⟨b,f,hb,hf,hi⟩ v hv hw
    exact hw' hb hf hi v hv hw
  choose! ys hy using build
  refine ⟨ys,fun q hq => (hy q hq).1,?_⟩
  intro hp v hv hd
  exact QuerySegmentsFlags.program h (family k d) P hP l
    (domain := fun q x => normalized P x ∧ Admissible ys q x)
    (fun _ _ _ => family_unitary k d _)
    (fun q hq v hv' => (hy q hq).2 (hp q hq) v hv'.1 hv'.2)
    v (ready_norm P h (fun q hq j => (scaled hh (hl q hq) j).2.1) hv hd)

end FourierSchur.QuerySegmentsSession

end
end

-- Interaction Layer Evolve Block
section

/-! Reading a partial alphabet on the active subword. Terms at a site
outside the window vanish at every coefficient of this slice. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve.Chart
open QueryCapacityPack (Sector)
open Finset QueryPrecision MixedConnection
open Collective (swapSum contractSum dual)
variable {S : Type} [Fintype S] [DecidableEq S] {n d j : ℕ} {c : Chart S n d j}
  {o : S → Bool} {A B : Finset S} {L R : Finset (Fin n)} {a b : Bool}

theorem Side.direct (h : c.Side A L) (u v : Fin j) (x : Sector S d) :
    ∑ s ∈ A, c.slice (letter s (c.alphabet u) (c.alphabet v) x) =
      QueryPrecision.direct L u v (c.slice x) := by
  let T := A.filter (fun s => s ∈ Set.range c.axis)
  have hs : T ⊆ A := filter_subset _ _
  unfold QueryPrecision.direct block
  rw [← sum_subset hs,_root_.sum_apply]
  · symm
    refine Finset.sum_bij (fun i hi => c.axis ⟨i,h.active hi⟩) ?_ ?_ ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨(h.image _).mp hi,⟨_,rfl⟩⟩
    · intro i hi l hl e
      exact congrArg Subtype.val (c.axis.injective e)
    · intro s hs
      obtain ⟨hm,t,rfl⟩ := mem_filter.mp hs
      exact ⟨t.val,(h.image t).mpr hm,rfl⟩
    · intro i hi
      exact (c.read_letter ⟨i,h.active hi⟩ _ _ x).symm
  · intro s ha hn
    have hm : s ∉ Set.range c.axis := fun he => hn (mem_filter.mpr ⟨ha,he⟩)
    exact c.miss s hm (fun he => hm (h.cover s ha he)) _ _ x

theorem Side.positive (h : c.Side A L) (ha : ∀ i ∈ A, o i = false)
    (u v : Fin j) (x : Sector S d) :
    c.slice (block o A (c.alphabet u) (c.alphabet v) x) =
      QueryPrecision.direct L u v (c.slice x) := by
  rw [block,_root_.sum_apply,map_sum,← h.direct]
  exact sum_congr rfl fun i hi => by rw [oriented,ha i hi]; rfl

theorem Side.negative (h : c.Side A L) (ha : ∀ i ∈ A, o i = true)
    (u v : Fin j) (x : Sector S d) :
    c.slice (block o A (c.alphabet u) (c.alphabet v) x) =
      -QueryPrecision.direct L v u (c.slice x) := by
  rw [block,_root_.sum_apply,map_sum,← h.direct,← sum_neg_distrib]
  exact sum_congr rfl fun i hi => by
    rw [oriented,ha i hi,if_pos rfl,dual,_root_.neg_apply,map_neg]

theorem read_coupling (hL : c.Side A L) (hR : c.Side B R)
    (ha : ∀ i ∈ A, o i = a) (hb : ∀ i ∈ B, o i = b)
    (v : Sector S d) :
    c.slice (coupling o A B (univ.map c.alphabet) v) =
      (if a ^^ b then (-1:ℂ) else 1) • interaction j L R (a ^^ b) (c.slice v) := by
  simp only [coupling,SiteConnection.omega,Finset.sum_map]
  cases a <;> cases b
  · rw [Finset.sum_comm]
    simp only [interaction,Bool.false_xor,Bool.false_eq_true,if_false,one_smul,
      swapSum,_root_.sum_apply,mul_apply_eq_comp,map_sum,hL.positive ha,hR.positive hb]
  · rw [Finset.sum_comm]
    simp only [interaction,Bool.false_xor,if_true,neg_smul,one_smul,
      contractSum,_root_.sum_apply,mul_apply_eq_comp,map_sum,hL.positive ha,hR.negative hb,
      map_neg,Finset.sum_neg_distrib]
  · simp only [interaction,Bool.xor_false,if_true,neg_smul,one_smul,
      contractSum,_root_.sum_apply,mul_apply_eq_comp,map_sum,hL.negative ha,hR.positive hb,
      Finset.sum_neg_distrib]
  · simp only [interaction,Bool.xor_self,Bool.false_eq_true,if_false,one_smul,
      swapSum,_root_.sum_apply,mul_apply_eq_comp,map_sum,hL.negative ha,hR.negative hb,
      map_neg,neg_neg]

end FourierSchur.InteractionLayerEvolve.Chart

end
end

-- Interaction Layer Evolve Expand
section

/-! Conditioning an entangled state on all occupied letters outside one
slot. The decomposition uses each background word once and includes
the inactive lanes with their fixed zero letter. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve.Chart
open Finset
open Tableaux (Word)
open QueryCapacityPack (Sector)
variable {S : Type} {n d j : ℕ} (c : Chart S n d j)

def background (x : S → Fin d) : Chart S n d j := { c with base := x }
def erase (x : S → Fin d) := (c.background x).restore (fun _ => c.blank)
def take (x : S → Fin d) (i : Fin n) : Fin j :=
  if h : i ∈ c.active then
    Function.extend c.alphabet id (fun _ => c.blank) (x (c.axis ⟨i,h⟩))
  else c.blank

def Ready (x : S → Fin d) := ∀ a : ↥c.active, x (c.axis a) ∈ Set.range c.alphabet

theorem take_pad (x : S → Fin d) : c.Padded (c.take x) := by
  intro i hi
  rw [take,dif_neg hi]

theorem take_at (x : S → Fin d) (a : ↥c.active) (u : Fin j)
    (h : x (c.axis a) = c.alphabet u) : c.take x a.val = u := by
  rw [take,dif_pos a.property]
  change Function.extend c.alphabet id (fun _ => c.blank) (x (c.axis a)) = u
  rw [h,c.alphabet.injective.extend_apply]
  rfl

theorem take_restore (x : S → Fin d) {w : Word n j} (hw : c.Padded w) :
    c.take ((c.background x).restore w) = w := by
  funext i
  by_cases h : i ∈ c.active
  · exact c.take_at _ ⟨i,h⟩ (w i) ((c.background x).at_axis w ⟨i,h⟩)
  · exact ((c.take_pad _ i h).trans (hw _ h).symm)

theorem erase_restore (x : S → Fin d) (w : Word n j) :
    c.erase ((c.background x).restore w) = c.erase x := by
  funext s
  unfold erase
  by_cases h : s ∈ Set.range c.axis
  · obtain ⟨a,rfl⟩ := h
    exact ((c.background ((c.background x).restore w)).at_axis (fun _ => c.blank) a).trans
      ((c.background x).at_axis (fun _ => c.blank) a).symm
  · exact ((c.background ((c.background x).restore w)).away (fun _ => c.blank) h).trans
      (((c.background x).away w h).trans ((c.background x).away (fun _ => c.blank) h).symm)

theorem restore_take {x : S → Fin d} (h : c.Ready x) :
    (c.background (c.erase x)).restore (c.take x) = x := by
  funext s
  by_cases hs : s ∈ Set.range c.axis
  · obtain ⟨a,rfl⟩ := hs
    obtain ⟨u,hu⟩ := h a
    exact ((c.background (c.erase x)).at_axis (c.take x) a).trans
      ((congrArg c.alphabet (c.take_at x a u hu.symm)).trans hu)
  · exact ((c.background (c.erase x)).away _ hs).trans ((c.background x).away (fun _ => c.blank) hs)

variable (P : (S → Fin d) → Prop)

def Closed : Prop := ∀ x, P x → ∀ w, P ((c.background x).restore w)
abbrev Kept := {x : S → Fin d // P x ∧ c.erase x = x}
abbrev Words := {w : Word n j // c.Padded w}

def pairEquiv (hr : ∀ x, P x → c.Ready x) (hc : c.Closed P) :
    {x : S → Fin d // P x} ≃ c.Kept P × c.Words where
  toFun x :=
    (⟨c.erase x.val,hc _ x.property _,c.erase_restore _ _⟩,⟨c.take x.val,c.take_pad x.val⟩)
  invFun y := ⟨(c.background y.1.val).restore y.2.val,hc _ y.1.property.1 _⟩
  left_inv x := Subtype.ext (c.restore_take (hr _ x.property))
  right_inv y := Prod.ext
    (Subtype.ext ((c.erase_restore _ _).trans y.1.property.2))
    (Subtype.ext (c.take_restore _ y.2.property))

variable [Fintype S] [DecidableEq S] {E : Type} [AddCommMonoid E] [Module ℂ E]

theorem expand (hr : ∀ x, P x → c.Ready x) (hc : c.Closed P) (v : Sector S d)
    (f : (S → Fin d) → E) :
    (∑ x : {x // P x}, v x.val • f x.val) =
      ∑ y : c.Kept P, ∑ w : Word n j,
        (c.background y.val).slice v w • f ((c.background y.val).restore w) := by
  rw [← Equiv.sum_comp (c.pairEquiv P hr hc).symm,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (∑ w : c.Words, v ((c.background y.val).restore w.val) •
    f ((c.background y.val).restore w.val)) = _
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro w hw
    have hn : ¬ c.Padded w := fun h => hw ⟨⟨w,h⟩,rfl⟩
    rw [slice_apply,if_neg (show ¬ (c.background y.val).Padded w from hn),zero_smul]
  · intro w
    rw [slice_apply,if_pos (show (c.background y.val).Padded w.val from w.property)]

end FourierSchur.InteractionLayerEvolve.Chart

end
end

-- Interaction Layer Width Chart
section

/-! Transfer a sector width bound to a masked half of a physical bucket. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve.Chart
open Tableaux WordCasimir SiteWidth BlockWidth Finset InteractionLayerWidth
variable {S : Type} [Fintype S] [DecidableEq S] {m n d j D : ℕ}
variable (c : Chart S n d j) (e : Fin m ≃ S) {A : Finset S} {L : Finset (Fin n)}

def pick (h : L ⊆ c.active) (i : Fin L.card) : ↥c.active :=
  ⟨(L.orderIsoOfFin rfl i).val,h (L.orderIsoOfFin rfl i).property⟩

def source (h : L ⊆ c.active) : Fin L.card ↪ Fin m where
  toFun i := e.symm (c.axis (c.pick h i))
  inj' := by
    intro i k he
    apply (L.orderIsoOfFin rfl).injective
    exact Subtype.ext (congrArg (fun a : ↥c.active => a.val) (c.axis.injective (e.symm.injective he)))

omit [Fintype S] [DecidableEq S] in
theorem source_le (hs : c.Side A L) :
    sites (c.source e hs.active) ⊆ A.map e.symm.toEmbedding := by
  intro b hb
  obtain ⟨i,_,rfl⟩ := mem_map.mp hb
  exact mem_map.mpr ⟨c.axis (c.pick hs.active i),(hs.image _).mp
    (L.orderIsoOfFin rfl i).property,rfl⟩

omit [Fintype S] [DecidableEq S] in
theorem source_not (h : L ⊆ c.active) (a : ↥c.active) {b : Fin m}
    (ha : c.axis a = e b) (hb : b ∉ sites (c.source e h)) : a.val ∉ L := by
  intro hm
  let i := (L.orderIsoOfFin rfl).symm ⟨a.val,hm⟩
  have hi : c.pick h i = a := by
    apply Subtype.ext
    change (L.orderIsoOfFin rfl i).val = a.val
    unfold i
    rw [OrderIso.apply_symm_apply]
  apply hb
  refine mem_map.mpr ⟨i,mem_univ _,?_⟩
  change e.symm (c.axis (c.pick h i)) = b
  rw [hi,ha,Equiv.symm_apply_apply]

theorem fits (hs : c.Side A L) {v : V m d} (hv : Bound (A.map e.symm.toEmbedding) D v) :
    QueryPhysical.fits D L (c.slice (QueryFlow.physical e v)) := by
  intro x
  let w (z : Word L.card j) := (wordEquiv L).symm (x,z)
  have outside_eq (z z' : Word L.card j) (i : Fin n) (hi : i ∉ L) : w z i = w z' i :=
    (BlockWidth.outside L x z ⟨i,mem_compl.mpr hi⟩).trans
      (BlockWidth.outside L x z' ⟨i,mem_compl.mpr hi⟩).symm
  let F (z : Word L.card j) : Word m d := c.restore (w z) ∘ e
  let z₀ : Word L.card j := fun _ => c.blank
  have pad (z z' : Word L.card j) (h : c.Padded (w z)) : c.Padded (w z') :=
    fun i hi => (outside_eq z' z i (fun h => hi (hs.active h))).trans (h i hi)
  unfold subword
  simp only [LinearEquiv.apply_symm_apply,slice_apply,QueryFlow.physical_apply]
  change Width D ((vec L.card j).symm fun z => if c.Padded (w z) then vec m d v (F z) else 0)
  by_cases hp : c.Padded (w z₀)
  · have hp' (z : Word L.card j) : c.Padded (w z) := pad _ z hp
    simp only [if_pos (hp' _)]
    refine read_sites (c.source e hs.active) (F := F)
      (QuerySegmentsWidth.child (c.source_le e hs) hv) c.alphabet ?_ ?_ z₀
    · intro z i
      change c.restore (w z) (e (e.symm (c.axis (c.pick hs.active i)))) = _
      rw [Equiv.apply_symm_apply,at_axis]
      exact congrArg c.alphabet (SiteRestriction.selected L x z i)
    · intro z z' b hb
      change c.restore (w z) (e b) = c.restore (w z') (e b)
      by_cases hr : e b ∈ Set.range c.axis
      · obtain ⟨a,ha⟩ := hr
        rw [← ha,at_axis,at_axis,outside_eq z z' a.val (c.source_not e hs.active a ha hb)]
      · rw [away c _ hr,away c _ hr]
  · have hnone (z : Word L.card j) : ¬ c.Padded (w z) := fun h => hp (pad _ _ h)
    simp only [if_neg (hnone _)]
    change Width D ((vec L.card j).symm 0)
    rw [map_zero]
    exact width_zero

end FourierSchur.InteractionLayerEvolve.Chart

end
end

-- Interaction Layer Wire Bank
section

/-! The common conjugating circuit removes the three-angle phases from
the bisection bank. The time passed to the unsigned pulse is negative. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerWire
open QuerySegmentsRotation QuerySegmentsTemplate QuerySegmentsParents
open QuerySegmentsBank QueryPulse
open QuerySegmentsLayer (Full)
open ModeDecomposition (rotation)
open QueryPrecision (evolution)
open QueryCutLevelRows (Strip Cuts)
open PrefixCoordinates (Sites)
variable {k d n p M D b f t : ℕ} {X J : Type} {xs : List (Strip k d)}

theorem cut_generator (hx : Cuts xs) (a : ℝ) (i : Fin 3) :
    QueryFlow.global (source k) (bank (source k) Prod.fst xs a i) =
      (a:ℂ)⁻¹ • TwistSites.turn (field xs) (QuerySegments.sample i) (hamiltonian xs) := by
  rw [bank,level,map_sum,joint hx,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => generator_action (lhs xs) (rhs xs) (source k)
    Prod.fst (fun l => (hx.1.solid l).1) (fun l => (hx.1.solid l).2) a _ _ _ j

theorem cut_pulse (hx : Cuts xs) (a u : ℝ) (i : Fin 3) :
    rotation (QueryFlow.global (source k) (bank (source k) Prod.fst xs a i)) u =
      rotation (field xs) (QuerySegments.sample i) *
        evolution (hamiltonian xs) a (-u) *
        rotation (field xs) (-QuerySegments.sample i) := by
  rw [cut_generator hx,scaled,evolution,evolution,conjugated]

theorem lay {n' g : ℕ} {x y : X → Model.Space n} {v w : X → Model.Space n'}
    (h : Layout p M d D b f v w) (hx : Reach x v g) (hy : Reach y w g) :
    Layout p M d D b (g+f) x y := by
  obtain ⟨I,hI,t,s,u,z,a,c,hs,hj,hv,hw,he⟩ := h
  exact ⟨I,hI,t,s,u,z,a,c,hs,hj,hx.trans hv,hy.trans hw,he⟩

variable [Fintype J] {τ : J → Model.Bits t} (hτ : Function.Injective τ)

def raw (xs : List (Strip k d)) (i : Fin 3) (v : X → J → Full k d) (x : X) (j : J) :=
  rotation (field xs) (-QuerySegments.sample i) (v x j)

def mid (xs : List (Strip k d)) (a : ℝ) (u : J → ℝ) (i : Fin 3) (v : X → J → Full k d)
    (x : X) (j : J) :=
  evolution (hamiltonian xs) a (-u j) (raw xs i v x j)

def target (xs : List (Strip k d)) (a : ℝ) (u : J → ℝ) (i : Fin 3) (v : X → J → Full k d)
    (x : X) (j : J) :=
  rotation (QueryFlow.global (source k) (bank (source k) Prod.fst xs a i)) (u j) (v x j)

abbrev enc (d : ℕ) (hτ : Function.Injective τ) (v : X → J → Full k d) (x : X) :=
  QueryCapacityPack.embed d (source k) hτ (WithLp.toLp 2 (v x))

theorem conjugators (hx : Cuts xs) (a : ℝ) (u : J → ℝ) (i : Fin 3)
    (v : X → J → Full k d) :
    Reach (enc d hτ v) (enc d hτ (raw xs i v)) (phaseFee k d) ∧
    Reach (enc d hτ (mid xs a u i v)) (enc d hτ (target xs a u i v)) (phaseFee k d) := by
  refine ⟨phase (source k) hτ hx (-QuerySegments.sample i) v,?_⟩
  have he : target xs a u i v = fun x j =>
      rotation (field xs) (QuerySegments.sample i) (mid xs a u i v x j) := by
    funext x j
    rw [target,cut_pulse hx,mul_apply_eq_comp,mul_apply_eq_comp]
    rfl
  rw [he]
  exact phase (source k) hτ hx (QuerySegments.sample i) (mid xs a u i v)

theorem cut_layout (hx : Cuts xs) (u : J → ℝ) (i : Fin 3) (v : X → J → Full k d)
    (h : Layout p M d D b f (enc d hτ (raw xs i v)) (enc d hτ (mid xs D u i v))) :
    Layout p M d D b (phaseFee k d + f) (enc d hτ v) (enc d hτ (target xs D u i v)) := by
  obtain ⟨hf,hg⟩ := conjugators hτ hx D u i v
  exact lay h hf hg.symm

end FourierSchur.InteractionLayerWire

end
end

-- Interaction Layer Share Path
section

/-! Serial composition of aligned routing, addressed query batches and
truncation of the digital pulse tables. Errors in a shared query are
charged once for the entire normalized vector. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model QueryPhysical QueryCapacity
open SchurControl (store energy)
open SmallCycleControl (off off_injective)
open InteractionLayerPrice (Paid peak)
open QuerySegmentsBank (Bank reach_norm)
variable {n m b p D M d G R g W : ℕ} {X : Type} {δ ε : ℝ} {lib : Library}
  {u : X × Positive M → Space n} {v : X × Positive M → Space m}

theorem collect_mono (a : X → ℂ) (h : ∀ i, ‖v i‖ ≤ ‖u i‖) (i : X) :
    ‖collect a v i‖ ≤ ‖collect a u i‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [collect,collect,energy _ (off_injective M),energy _ (off_injective M)]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases h₀ : 0 < k.val
  · rw [insert,insert,dif_pos h₀,dif_pos h₀]
    exact pow_le_pow_left₀ (norm_nonneg _) (h _) _
  · rw [insert,insert,dif_neg h₀,dif_neg h₀,norm_smul,norm_smul,
      show ‖NandCompiler.ket (NandCompiler.zeros m)‖ = 1 from ExactThree.ket_norm _,
      show ‖NandCompiler.ket (NandCompiler.zeros n)‖ = 1 from ExactThree.ket_norm _]

theorem collect_dist (a : X → ℂ) (u v : X × Positive M → Space n) (i : X) :
    ‖collect a u i - collect a v i‖^2 = ∑ k : Positive M, ‖u (i,k) - v (i,k)‖^2 := by
  have he : collect a u i - collect a v i =
      store off (fun k => insert a u (i,k) - insert a v (i,k)) := by
    simp only [collect,store,map_sub,Finset.sum_sub_distrib]
  rw [he,energy _ (off_injective M),
    ← Fintype.sum_subtype_add_sum_subtype (fun k : Fin (M+1) => 0 < k.val)]
  have hz (k : {k : Fin (M+1) // ¬ 0 < k.val}) :
      ‖insert a u (i,k.val) - insert a v (i,k.val)‖^2 = 0 := by
    rw [insert,insert,dif_neg k.property,dif_neg k.property,sub_self,norm_zero]
    exact zero_pow (by decide)
  simp only [hz,Finset.sum_const_zero,add_zero]
  exact Finset.sum_congr rfl fun k _ => by rw [insert,insert,dif_pos k.property,dif_pos k.property]

theorem schedule_norm {l : List (ℕ × ℕ)} {v : X × Positive M → Space n}
    (h : Schedule p D l u v) (i : X × Positive M) : ‖v i‖ = ‖u i‖ := by
  induction l generalizing u with
  | nil => rw [show u = v from h]
  | cons q l ih =>
    obtain ⟨z,hz,hl⟩ := h
    exact (ih hl).trans (hz.norm _)

/-- The two natural costs are ordinary work and the sum of requested
slot sizes. The real parameter records only the ideal numerical loss. -/
inductive Path (p D M d : ℕ) (X : Type) :
    {n m : ℕ} → (X × Positive M → Space n) → (X × Positive M → Space m) →
    ℕ → ℕ → ℝ → Prop
  | wire {n m g : ℕ} {u : X × Positive M → Space n} {v : X × Positive M → Space m} :
      Reach u v g → Path p D M d X u v (gateCost M g) 0 0
  | query {n : ℕ} {l : List (ℕ × ℕ)} {u v : X × Positive M → Space n} :
      Suitable M d l → Schedule p D l u v → Path p D M d X u v 0 (work l) 0
  | loss {n : ℕ} {ε : ℝ} {u v : X × Positive M → Space n} :
      0 ≤ ε → (∀ i, ‖v i‖ ≤ ‖u i‖) →
      (∀ a : X → ℂ, (∀ i, ‖collect a u i‖ ≤ 1) → ∀ i, ∑ k : Positive M, ‖u (i,k)-v (i,k)‖^2 ≤ ε^2) →
      Path p D M d X u v 0 0 ε
  | trans {n m b g f W V : ℕ} {ε η : ℝ} {u : X × Positive M → Space n}
      {v : X × Positive M → Space m} {z : X × Positive M → Space b} :
      Path p D M d X u v g W ε → Path p D M d X v z f V η →
      Path p D M d X u z (g+f) (W+V) (ε+η)
  | mono {n m g f W V : ℕ} {ε η : ℝ} {u : X × Positive M → Space n}
      {v : X × Positive M → Space m} :
      Path p D M d X u v g W ε → g ≤ f → W ≤ V → ε ≤ η → Path p D M d X u v f V η

theorem Path.contract (h : Path p D M d X u v g W ε) (i : X × Positive M) : ‖v i‖ ≤ ‖u i‖ := by
  induction h with
  | wire hw => exact (reach_norm hw _).le
  | query _ hq => exact (schedule_norm hq _).le
  | loss _ hn _ => exact hn _
  | trans _ _ ha hb => exact hb.trans ha
  | mono _ _ _ _ ih => exact ih

theorem Path.paid (h : Path p D M d X u v g W ε) (hB : Bank lib p M d D G R δ)
    (a : X → ℂ) (hx : ∀ i, ‖collect a u i‖ ≤ 1) :
    Paid lib (collect a u) (collect a v) (g + W*G) (W*G) (peak M D G)
      (ε + W*(δ + roundoff p M d D)) := by
  induction h with
  | wire hw =>
    simp only [zero_mul,add_zero,Nat.cast_zero]
    exact Paid.ordinary (collect_reach a hw).close
  | query hs hq =>
    rw [zero_add,zero_add]
    have ht := hB.tolerance
    exact (run_paid hB a hs hq hx).mono le_rfl le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count_le _ hs))
        (by unfold roundoff; positivity))
  | loss he _ hu =>
    simp only [zero_mul,add_zero,Nat.cast_zero]
    exact Paid.ordinary (Close.of_norm fun i => (sq_le_sq₀ (norm_nonneg _) he).mp
      ((collect_dist a _ _ i).trans_le (hu a hx i)))
  | trans h₁ _ ih₁ ih₂ =>
    have ht := (ih₁ hx).trans (ih₂ (fun i => (collect_mono a h₁.contract i).trans (hx i)))
    exact ht.mono (le_of_eq (by ring)) (le_of_eq (by ring)) le_rfl
      (le_of_eq (by push_cast; ring))
  | mono _ hg hw he ih =>
    have ht := hB.tolerance
    have hf := Nat.mul_le_mul_right G hw
    exact (ih hx).mono (Nat.add_le_add hg hf) hf le_rfl
      (add_le_add he (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw)
        (by unfold roundoff; positivity)))

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Ledger Select
section

/-! A single length can be activated coherently, preserving the ordered
list of calls. The multi-length version adds the actual costs of successive
tests and uses only the error estimate on each selected branch. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLedger
open Model Control BitCircuit NandCompiler RoutingCircuit GridFlagAux
open QueryPhysical (Library Extended Billed)
open SmallCycleControl SchurControl ShuffleLift
open SmallCapacity (flag stage fee mark)
open InteractionLayerPrice (Paid)
variable {n N m k B F g p q : ℕ} {X : Type} {H δ : ℝ}
  {lib : Library} {l : List ℕ}

theorem choose_one (i : Digit k) {c : Circuit N} (hc : Billed (Extended lib) c g l) :
    ∃ d : Circuit (registers k+N), ∃ f ≤ 22*g, Billed (Extended (Guard lib)) d f l ∧
    ∀ (j : Digit k) (x : Space N),
      run d (tagged (flag i j) x) = tagged (flag i j) (if j = i then run c x else x) := by
  let s : Layout (registers k) 1 (bits k) := turn (flat (bits k) 1)
  let e := turn (flat (registers k) N)
  obtain ⟨d,f,hf,hd,ed⟩ := control hc
  refine ⟨place (promote e s) d,f,hf,hd.place _,?_⟩
  intro j x
  have h : flag i j (s (.inl 0)) = decide (j = i) := by
    unfold SmallCapacity.flag
    rw [GridFlagAux.code_pair]
    exact pack_right (flat (bits k) 1) (code (decide (j = i))) (code j) 0
  apply (Model.split e).injective
  apply PiLp.ext
  intro v
  rw [promote_control e s _ _ d ed]
  simp only [e,tagged,slot_block]
  by_cases hv : v = flag i j
  · subst v
    simp only [h,if_true,decide_eq_true_eq]
  · simp [hv]

theorem choose_error (i : Digit k) (h : m ≤ N) {c : Circuit N} (hc : Billed (Extended lib) c g l)
    (x y : X → Digit k → Space m) (err : X → ℝ)
    (other : ∀ b j, j ≠ i → x b j = y b j)
    (active : ∀ b, ‖run c (ReachPad h (x b i))-ReachPad h (y b i)‖ ≤ err b) :
    ∃ d : Circuit (registers k+N), ∃ f ≤ 22*g, Billed (Extended (Guard lib)) d f l ∧
      ∀ b, ‖run d (ReachPad (Nat.add_le_add_left h (registers k)) (store (flag i) (x b)))-
        ReachPad (Nat.add_le_add_left h (registers k)) (store (flag i) (y b))‖ ≤ err b := by
  obtain ⟨d,f,hf,hd,ed⟩ := choose_one i hc
  refine ⟨d,f,hf,hd,fun b => ?_⟩
  unfold store
  simp only [map_sum,← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Reach.pad_front h,Reach.pad_front h]
    unfold tagged at ed
    rw [ed,if_pos rfl,← map_sub,LinearIsometry.norm_map]
    exact active b
  · intro j _ hj
    rw [Reach.pad_front h,Reach.pad_front h]
    unfold tagged at ed
    rw [ed,if_neg hj,other b j hj,sub_self]

theorem surround {x y : X → Space n} {u v : X → Space m}
    (a : Reach x u p) (b : Reach v y q)
    (h : Paid lib u v B F H δ) : Paid lib x y (p+B+q) F H δ := by
  simpa only [zero_add,add_zero] using
    (((Paid.ordinary a.close).trans h).trans (Paid.ordinary b.close))

theorem select (i : Digit k) (u v : X → Digit k → Space n)
    (same : ∀ b j, j ≠ i → u b j = v b j)
    (h : Paid lib (fun b => u b i) (fun b => v b i) B F H δ) :
    Paid (Guard lib) (fun b => store off (u b)) (fun b => store off (v b))
      (fee k + 22*B + fee k) F H δ := by
  obtain ⟨N,hx,hy,ha,hb,c,g,hg,l,hl,hm,hbill,he⟩ := h
  obtain ⟨d,f,hf,hd,ed⟩ := choose_error i hx hbill u v (fun _ => δ) same he
  refine surround (mark i u) (mark i v).symm ?_
  exact ⟨_,Nat.add_le_add_left hx _,Nat.add_le_add_left hx _,by omega,by omega,
    d,f,by omega,l,hl,hm,hd,ed⟩

theorem stages (u v : X → Digit k → Space n)
    (h : ∀ i, Paid lib (fun x => u x i) (fun x => v x i) B F H δ)
    (s : Finset (Digit k)) :
    Paid (Guard lib) (fun x => store off (u x)) (fun x => store off (stage u v s x))
      (s.card*(fee k+22*B+fee k)) (s.card*F) H (s.card*δ) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : stage u v ∅ = u := by funext x j; simp [stage]
    rw [e,Finset.card_empty,Nat.cast_zero,zero_mul,zero_mul,zero_mul]
    exact Paid.ordinary (Reach.refl _).close
  | @insert i s hi ih =>
    have e : ∀ b j, j ≠ i → stage u v s b j = stage u v (insert i s) b j := by
      intro b j hj
      simp only [stage,Finset.mem_insert,hj,false_or]
    have a := select i (stage u v s) (stage u v (insert i s)) e
      (B:=B) (δ:=δ) (F:=F) (H:=H) (lib:=lib) (by simpa only [stage,hi,if_false,Finset.mem_insert_self,if_true] using h i)
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_mul,one_mul,add_mul,one_mul]
    exact ih.trans a

theorem all (u v : X → Digit k → Space n)
    (h : ∀ i, Paid lib (fun x => u x i) (fun x => v x i) B F H δ) :
    Paid (Guard lib) (fun x => store off (u x)) (fun x => store off (v x))
      ((k+1)*(fee k+22*B+fee k)) ((k+1)*F) H (((k:ℝ)+1)*δ) := by
  have p : stage u v Finset.univ = v := by funext x j; simp [stage]
  have e : (Finset.univ : Finset (Digit k)).card = k+1 :=
    Finset.card_univ.trans (Fintype.card_fin _)
  have t := stages u v h Finset.univ
  rw [p,e,Nat.cast_add,Nat.cast_one] at t
  exact t

end FourierSchur.InteractionLayerLedger

end
end

-- Small Convert Wire
section

/-! Charge both external encodings. The two tableau records are in
entry order, with the length stored in the common Fourier frame. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
noncomputable section
namespace FourierSchur.SmallConvert
open BitCircuit RoutingCircuit LabelConversion Model NandCompiler
open Tableaux hiding width
open RectWire (Packet)
open SmallValid (label Label)
open DecodeWiring (frame coords fee Frame)
variable {n : ℕ}

theorem in_fee (n : ℕ) :
    192*(n*(7*Nat.clog 2 n+9)+(n*4+1)*(digits n*2+2))
      +3*(width (Packet n)+width (Fin n → Fin n)) ≤ rowCost n := by
  simp only [Packet,packed_width,width_function,Fintype.card_fin]
  have h : Nat.clog 2 n ≤ digits n := Nat.clog_mono_right 2 (Nat.le_succ n)
  change 192*_+3*((n*4+1)*digits n+n*Nat.clog 2 n) ≤ _
  unfold rowCost
  nlinarith [Nat.mul_le_mul_left n h,Nat.zero_le (n*digits n),Nat.zero_le (n*digits n^2),
    Nat.zero_le (n*digits n^3),Nat.zero_le (digits n^3)]

theorem in_basis (hn : 0 < n) :
    Reach (fun g : Perm n => ket ((FourierCode.code n).input ⟨Fin.last n,g⟩))
      (fun g => ket (SmallDigits.digits n g)) (rowCost n+n*rowCost n) := by
  have h := (Reach.of_from (unpack hn) (repack n)).mono (in_fee n)
  simp only [packet_code] at h
  exact h.trans (to_digits hn)

theorem packed (n : ℕ) : From (@coords n) label 0 := by
  have h := From.self (@coords n)
  exact (h.fst.map (pack_cost_zero _ _)).pair (h.snd.map (pack_cost_zero _ _))

theorem unpacked (n : ℕ) : From (@label n) coords 0 := by
  have h := From.self (@label n)
  exact (h.fst.map (unpack_cost_zero _ _)).pair (h.snd.map (unpack_cost_zero _ _))

theorem out_fee (n : ℕ) :
    192*(4*n*fee n+0+(0+(n*4+1)*(digits n*2+2)))
      +3*(width (Frame n)+width (Label n)) ≤ rowCost n := by
  have h : Nat.clog 2 n ≤ digits n := Nat.clog_mono_right 2 (Nat.le_succ n)
  change 192*_+3*((n*4+1)*digits n+(n*(Nat.clog 2 n+Nat.clog 2 n)+
    n*(Nat.clog 2 n+Nat.clog 2 n))) ≤ _
  unfold rowCost fee
  nlinarith [Nat.mul_le_mul_left n h,Nat.zero_le (n*digits n),Nat.zero_le (n*digits n^2),
    Nat.zero_le (n*digits n^3),Nat.zero_le (digits n^3)]

theorem out_basis (hn : 0 < n) :
    Reach (fun L : FourierLabel n => ket (code (label L)))
      (fun L => ket ((FourierCode.code n).output ⟨Fin.last n,L⟩)) (rowCost n) := by
  have h := (Reach.of_from ((DecodeWiring.forward hn).trans (packed n))
    ((unpacked n).trans (DecodeWiring.backward n))).mono (out_fee n)
  simp only [DecodeWiring.frame_code] at h
  exact h.symm

end FourierSchur.SmallConvert

end
end

-- Small Growth Basis
section

/-! Physically move a growth label to the leading wires, with no
register containing either the old paths or the chosen address left. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.SmallGrowth
open Model NandCompiler BitCircuit SmallFourier
open SmallValid (Label)
open scoped Classical
variable {k n : ℕ}

def mapRoom (k : ℕ) :=
  width (Input k) + width (Label (k+1)) + max (forwardSpace k) (inverseSpace k)
def mapCost (k : ℕ) :=
  forwardCost k + (width (Input k) + width (Label (k+1))) + inverseCost k

theorem basis (hk : 0 < k) (hn : mapRoom k ≤ n)
    (hi : width (Input k) ≤ n) (ho : width (Label (k+1)) ≤ n) :
    ∃ c : Circuit n, c.length ≤ mapCost k ∧ ∀ p : Step k,
      run c (ReachPad hi (ket (code (pre p)))) = ReachPad ho (ket (code (post p))) := by
  have h := SmallBatch.bridge (forward_circuit hk) (inverse_circuit hk)
    (forward hk) (inverse hk) (n:=n) hn
  exact h

end FourierSchur.SmallGrowth

end
end

-- Small Amplify TM
section

/-! # A.7. Generating the variable-length amplitude amplification program

The round count can greatly exceed the bit length of the input. The
repetition machine tests for an empty body before expanding any counter,
so that a vacuous loop never needs time proportional to the round count.
The inverse is generated from the same program with the same precision.
-/

set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section
namespace FourierSchur.SmallAmplifyTM
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryScan
open EffectiveLibrarySigned (nonemptyReader)
open EffectiveLibraryInteger (tuple)
open A2TM SmallEraseTM
open Polynomial (X eval_X)
open TMPlaceCore (fast_unsigned)
variable {α : Type} {n p : ℕ} {C : Circuit n} {s : Tape}

def copies (xs : List α) (r : ℕ) : List α :=
  (List.range r).flatMap (fun _ => xs)

theorem copies_succ (xs : List α) (r : ℕ) :
    copies xs (r+1) = copies xs r ++ xs := by
  simp only [copies,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem copies_length (xs : List α) (r : ℕ) : (copies xs r).length = r*xs.length := by
  induction r with
  | zero => simp [copies]
  | succ r ih => rw [copies_succ,List.length_append,ih,Nat.succ_mul]

theorem copies_stream (h : Stream p C s) (r : ℕ) :
    Stream p (copies C r) (copies s r) := by
  induction r with
  | zero => exact Stream.empty p n
  | succ r ih => rw [copies_succ,copies_succ]; exact ih.append h

def count (s : Tape) (r : ℕ) := if !s.isEmpty then r else 0

theorem copies_count (s : Tape) (r : ℕ) : copies s (count s r) = copies s r := by
  cases s with
  | nil =>
    have h (j : ℕ) : copies ([] : Tape) j = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp [copies_length]
    rw [h,h]
  | cons => rfl

theorem count_le (h : Stream p C s) (r : ℕ) : count s r ≤ (copies C r).length := by
  rw [copies_length]
  obtain ⟨ts,hs,rfl⟩ := h
  cases hs with
  | nil => exact Nat.zero_le _
  | cons =>
    apply le_trans (b:=r)
    · unfold count
      split <;> omega
    · exact Nat.le_mul_of_pos_right r (by simp)

theorem nonempty_fast : Fast (fun s : Tape => !s.isEmpty) := by
  have h : Poly (read nonemptyReader) := poly_read _
  have e (x : Tape) : scan nonemptyReader true x = [.bit true] := by
    induction x with
    | nil => rfl
    | cons _ _ ih => exact ih
  have he (s : Tape) : read nonemptyReader s = code (!s.isEmpty) := by
    cases s with
    | nil => rfl
    | cons => exact e _
  exact TMList.writes_congr h he

theorem count_fast : Fast (fun a : Tape × ℕ => count a.1 a.2) := by
  have h := fast_id (α:=Tape × ℕ)
  exact (nonempty_fast.comp h.fst).branch h.snd (fast_const 0)

theorem copies_fast : Fast (fun a : Tape × Ix => copies a.1 a.2.val) := by
  have h := fast_id (α:=Tape × Ix)
  exact fast_range (Small.of_fast h.snd) (fun a _ => a.1)
    (fast_id (α:=(Tape × Ix) × Ix)).fst.fst

variable {width : ℕ → ℕ} {D : ∀ k, Circuit (width k)} {r : ℕ → ℕ}

theorem counted_output {ι : Type} {w : ι → ℕ} {x body : ι → Tape} {reps : ι → ℕ}
    (hb : Writes w x body) (hr : Writes w x (fun i => code (reps i)))
    (hc : ∀ i, count (body i) (reps i) ≤ w i) :
    Writes w x (fun i => copies (body i) (reps i)) := by
  have hh := (fast_unsigned.comp count_fast).apply
    (u:=fun i => (body i,reps i)) (tuple (f:=body) hb hr)
  have hu : Writes w x (fun i => code (Ix.mk (count (body i) (reps i)))) := by
    apply EffectiveLibraryArithmetic.decode (n:=fun i => count (body i) (reps i)) hh X
    intro i
    rw [eval_X]
    exact hc i
  have hout := copies_fast.apply (u:=fun i => (body i,Ix.mk (count (body i) (reps i))))
    (tuple (f:=body) hb hu)
  exact TMList.writes_congr hout (fun i => copies_count (body i) (reps i))

theorem uniform_copies (h : Generation.Uniform parameters width D) (hr : Fast r)
    (hr₁ : ∀ k, 1 ≤ r k) :
    Generation.Uniform parameters width (fun k => copies (D k) (r k)) := by
  let E := fun k => copies (D k) (r k)
  obtain ⟨y,hy,hd⟩ := (uniform_iff _ _).mp h
  have hY : Writes (charge parameters E) (query parameters) y := by
    refine hy.reindex id X ?_
    intro t
    simp only [eval_X,id,charge,E,copies_length]
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.le_mul_of_pos_left _ (hr₁ t.1)) _) _
  have hhead := (fast_unsigned.comp TMParse.number_fast).apply (u:=y) hY
  have hb : Writes (charge parameters E) (query parameters) (fun t => TMParse.rest (y t)) :=
    TMParse.rest_fast.apply (u:=y) hY
  have hr' : Writes (charge parameters E) (query parameters) (fun t => code (r t.1)) := by
    have hq : Poly (fun s : Tape => code (r (TMParse.number s))) := hr.comp TMParse.number_fast
    have hp := hq.apply (query_bound parameters E)
    simpa only [query_eq,TMParse.number_unsigned] using hp
  have hs (t : ℕ × ℕ) : Stream t.2 (D t.1) (TMParse.rest (y t)) := by
    obtain ⟨ts,ht,he⟩ := hd t
    exact ⟨ts,ht,by rw [he,TMParse.rest_unsigned]⟩
  have hl := counted_output hb hr' (fun t => (count_le (hs t) (r t.1)).trans
    (show (E t.1).length ≤ charge parameters E t by unfold charge; omega))
  apply (uniform_iff _ _).mpr
  refine ⟨_,hhead.append hl,?_⟩
  intro t
  obtain ⟨ts,ht,he⟩ := copies_stream (hs t) (r t.1)
  have hw : TMParse.number (y t) = width t.1 := by
    obtain ⟨_,_,h⟩ := hd t
    rw [h,TMParse.number_unsigned]
  refine ⟨ts,ht,?_⟩
  exact congrArg₂ List.append (congrArg unsigned hw) he

theorem program_series (A S D : Circuit n) (r : ℕ) :
    SmallAmplify.program A S D r = A ++ copies (S ++ dagger A ++ D ++ A) r := by
  induction r with
  | zero => simp [SmallAmplify.program,copies]
  | succ r ih => simp only [SmallAmplify.program,ih,copies_succ,List.append_assoc]

theorem uniform_program {A S : ∀ k, Circuit (width k)}
    (ha : Generation.Uniform parameters width A)
    (hs : Generation.Uniform parameters width S)
    (hd : Generation.Uniform parameters width D)
    (hr : Fast r) (hr₁ : ∀ k, 1 ≤ r k) :
    Generation.Uniform parameters width
      (fun k => SmallAmplify.program (A k) (S k) (D k) (r k)) := by
  have h := TMAdjoint.uniform_append (TMAdjoint.uniform_append
    (TMAdjoint.uniform_append hs (TMAdjoint.uniform_dagger ha)) hd) ha
  simp only [program_series]
  exact TMAdjoint.uniform_append ha (uniform_copies h hr hr₁)

theorem calls_fast : Fast SmallLayer.calls :=
  fast_rounds bits_small

theorem uniform_walk_program {A S : ∀ k, Circuit (width k)}
    (ha : Generation.Uniform parameters width A)
    (hs : Generation.Uniform parameters width S)
    (hd : Generation.Uniform parameters width D) :
    Generation.Uniform parameters width
      (fun k => SmallAmplify.program (A k) (S k) (D k) (SmallLayer.calls k)) :=
  uniform_program ha hs hd calls_fast (fun k => (SmallErase.scale (SmallCycleControl.bits k)).1)

theorem uniform_walk_inverse {A S : ∀ k, Circuit (width k)}
    (ha : Generation.Uniform parameters width A)
    (hs : Generation.Uniform parameters width S)
    (hd : Generation.Uniform parameters width D) :
    Generation.Uniform parameters width
      (fun k => dagger (SmallAmplify.program (A k) (S k) (D k) (SmallLayer.calls k))) :=
  TMAdjoint.uniform_dagger (uniform_walk_program ha hs hd)

end FourierSchur.SmallAmplifyTM

end
end

-- Small Reflection TM
section

/-! # A.7. Generating signed tests on a shared bank

The marker is printed for any pair of binary widths. Both signs use the
first wire following the data, before the test workspace. A test computes
the Boolean flag; the adjoint of that very test removes every changed bit.
-/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.SmallReflectionTM
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open A2TM SmallEraseTM
open TMPlaceCore (fast_unsigned cat)
open NandCompiler (ket join left right zeros clean_ket expand)
open SmallReflection (phase weight phase_ket)
open EffectiveLibraryBinary (nat_add)
variable {n a p : ℕ} {b : Bool}

def wire (n a : ℕ) : Fin (n+(1+a)) := right n (1+a) (left 1 a 0)

theorem wire_val (n a : ℕ) : (wire n a).val = n := rfl

def marker (b : Bool) (n a : ℕ) : Gate (n+(1+a)) :=
  DyadicFlag.signGate (wire n a) b (-1) (by simp)

def localSign (b : Bool) : UnitaryOn 1 :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun j : Bits 1 =>
    if j 0 = b then Control.scalar (-1) (by simp) else LinearIsometryEquiv.refl ℂ ℂ)

theorem localSign_entry (b : Bool) (x y : Bits 1) :
    entry 1 (localSign b) x y = if x = y then weight (x 0) b else 0 := by
  change (if x 0 = b then Control.scalar (-1) _ else LinearIsometryEquiv.refl ℂ ℂ)
    ((EuclideanSpace.single y 1 : Space 1) x) = _
  simp only [PiLp.single_apply,weight]
  split_ifs <;> simp [Control.scalar]

theorem marker_numerators (b : Bool) :
    ∃ A : Ix → Numerators 1, Fast A ∧ ∀ i, Accurate (localSign b) (A i) i.val := by
  apply matrix_printer (fun _ => localSign b) (Small.of_fast (fast_id (α:=Ix)))
  intro x y
  have h₀ := @printable_exact Ix _ _ Exact.zero
  have h₁ := @printable_exact Ix _ _ Exact.one
  simp only [localSign_entry,weight]
  split
  · split
    · simp only [Complex.neg_re,Complex.one_re,Complex.neg_im,Complex.one_im,neg_zero]
      exact ⟨@Printable.neg Ix _ _ h₁,h₀⟩
    · exact ⟨h₁,h₀⟩
  · exact ⟨h₀,h₀⟩

theorem marker_record (n a : ℕ) (A : Numerators 1) (h : Accurate (localSign b) A p) :
    Describes p (marker b n a) (recordOne n A) := by
  have hw : TMParse.wire (marker b n a) 0 = n := by
    change (BinaryQFT.localLayout (BinaryQFT.oneWire (wire n a)) (.inl 0)).val = n
    rw [BinaryQFT.layout_active]
    exact wire_val n a
  refine ⟨A,h,?_⟩
  rw [TMMatrix.record_eq (marker b n a) A,(TMParse.one_heading (marker b n a) rfl).1,hw]
  rfl

variable {w t : ℕ → ℕ}

theorem uniform_marker (b : Bool) (hw : Fast w) (ht : Fast t) :
    Generation.Uniform parameters (fun k => w k + (1 + t k))
      (fun k => [marker b (w k) (t k)]) := by
  let D := fun k => [marker b (w k) (t k)]
  obtain ⟨A,hA,h⟩ := marker_numerators b
  have hn : Poly (fun s : Tape => code (TMParse.number s)) := TMParse.number_fast
  have hk : Writes (charge parameters D) (query parameters) (fun q => code q.1) := by
    have h' := hn.apply (query_bound parameters D)
    simpa only [query_eq,TMParse.number_unsigned] using h'
  have hq := (fast_id (α:=Ix × Ix)).snd.apply (u:=input) (parse D)
  have hi := EffectiveLibraryInteger.tuple (f:=fun q : ℕ × ℕ => q.1)
    (g:=fun q => Ix.mk q.2) hk hq
  have hp := fast_id (α:=ℕ × Ix)
  have hw' := hw.comp hp.fst
  have ht' := ht.comp hp.fst
  have hd := nat_add.comp (hw'.pair (nat_add.comp ((fast_const 1).pair ht')))
  have out := cat (fast_unsigned.comp hd) (fast_recordOne hw' (hA.comp hp.snd))
  apply (uniform_iff parameters D).mpr
  refine ⟨_,out.apply (u:=fun q : ℕ × ℕ => (q.1,Ix.mk q.2)) hi,?_⟩
  intro q
  refine ⟨[recordOne (w q.1) (A ⟨q.2⟩)],.cons (marker_record _ _ _ (h ⟨q.2⟩)) .nil,?_⟩
  rw [List.flatten_cons,List.flatten_nil,List.append_nil]
  rfl

theorem uniform_pair (b : Bool) :
    Generation.Uniform parameters (fun k => k.unpair.1 + (1+k.unpair.2))
      (fun k => [marker b k.unpair.1 k.unpair.2]) :=
  uniform_marker b TMPair.unpair.fst TMPair.unpair.snd

theorem uniform_pair_inverse (b : Bool) :
    Generation.Uniform parameters (fun k => k.unpair.1 + (1+k.unpair.2))
      (fun k => dagger [marker b k.unpair.1 k.unpair.2]) :=
  TMAdjoint.uniform_dagger (uniform_pair b)

/-- Only the flag value on clean ancillary input is needed. Uncomputation
    uses the inverse of the identical test, even if other wires changed. -/
def Sets (f : Bits n → Bool) (T : Circuit (n+(1+a))) : Prop :=
  ∀ x : Bits n, ∃ y, run T (ket (join x (zeros (1+a)))) = ket y ∧ y (wire n a) = f x

def reflect (b : Bool) (T : Circuit (n+(1+a))) : Circuit (n+(1+a)) :=
  T ++ [marker b n a] ++ dagger T

theorem reflect_length (b : Bool) (T : Circuit (n+(1+a))) :
    (reflect b T).length = 2*T.length + 1 := by
  rw [reflect,List.length_append,List.length_append,List.length_singleton,dagger_cost]
  omega

theorem reflect_run (b : Bool) {f : Bits n → Bool} {T : Circuit (n+(1+a))}
    (h : Sets f T) (v : Space n) :
    run (reflect b T) (clean n (1+a) v) = clean n (1+a) (phase f b v) := by
  have hc (x : Bits n) : run (reflect b T) (clean n (1+a) (ket x)) =
      clean n (1+a) (phase f b (ket x)) := by
    obtain ⟨y,hy,ey⟩ := h x
    have hg : run [marker b n a] (ket y) = weight (f x) b • ket y := by
      change (DyadicFlag.signGate _ b (-1) _).act _ = _
      rw [DyadicFlag.sign_on,ey]
      rfl
    rw [phase_ket,map_smul,clean_ket,reflect,run_append,run_append,hy,hg,map_smul,← hy,
      run_dagger,LinearIsometryEquiv.symm_apply_apply]
  rw [← expand v]
  simp only [map_sum,map_smul,hc]

theorem phase_twice (b : Bool) (f : Bits n → Bool) (v : Space n) :
    phase f b (phase f b v) = v := by
  apply PiLp.ext
  intro x
  simp only [SmallReflection.phase_apply,weight]
  split <;> simp

theorem reflect_inverse_run (b : Bool) {f : Bits n → Bool} {T : Circuit (n+(1+a))}
    (h : Sets f T) (v : Space n) :
    run (dagger (reflect b T)) (clean n (1+a) v) = clean n (1+a) (phase f b v) := by
  apply (run (reflect b T)).injective
  rw [run_dagger,LinearIsometryEquiv.apply_symm_apply,reflect_run b h,phase_twice]

variable {T : ∀ k, Circuit (w k + (1+t k))}

theorem uniform_reflect (b : Bool) (hw : Fast w) (ht : Fast t)
    (hT : Generation.Uniform parameters (fun k => w k + (1+t k)) T) :
    Generation.Uniform parameters (fun k => w k + (1+t k)) (fun k => reflect b (T k)) :=
  TMAdjoint.uniform_append (TMAdjoint.uniform_append hT (uniform_marker b hw ht))
    (TMAdjoint.uniform_dagger hT)

theorem uniform_reflect_inverse (b : Bool) (hw : Fast w) (ht : Fast t)
    (hT : Generation.Uniform parameters (fun k => w k + (1+t k)) T) :
    Generation.Uniform parameters (fun k => w k + (1+t k))
      (fun k => dagger (reflect b (T k))) :=
  TMAdjoint.uniform_dagger (uniform_reflect b hw ht hT)

end FourierSchur.SmallReflectionTM

end
end

-- Small Uniform Drop
section

/-! # A.7. Move the tableau paths across a blank digit by a canonical sequence of SWAPs -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform
open Model BinaryQFT SmallCycleControl SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

theorem switch_basis (a b : Fin n) (x : Bits n) :
    run (switchWires a b) (ket x) = ket (x ∘ Equiv.swap a b) := by
  apply PiLp.ext
  intro z
  have e : z ∘ Equiv.swap a b = x ↔ z = x ∘ Equiv.swap a b := by
    constructor <;> intro h <;> funext i <;>
      simpa using congrFun h (Equiv.swap a b i)
  rw [switch_apply]
  simp only [ket,PiLp.single_apply,e]

def front (t : ℕ) (i : Fin n) : Fin (t+n) := ⟨i.val,by omega⟩
def back (t : ℕ) (i : Fin n) : Fin (t+n) := ⟨t+i.val,by omega⟩

theorem different (ht : 0 < t) (i : Fin n) : front t i ≠ back t i := by
  intro h
  have e : i.val = t + i.val := congrArg Fin.val h
  omega

def pull (t n : ℕ) : (j : ℕ) → j ≤ n → Circuit (t+n)
  | 0, _ => []
  | j+1, h => pull t n j (Nat.le_of_succ_le h) ++
      switchWires (front t (⟨j,h⟩ : Fin n)) (back t ⟨j,h⟩)

def peek (x : Bits n) (i : ℕ) := if hi : i < n then x ⟨i,hi⟩ else false

def intermediate (t j : ℕ) (x : Bits n) : Bits (t+n) :=
  fun i => if i.val < j then peek x i.val else if i.val < t+j then false else peek x (i.val-t)

theorem initial (t : ℕ) (x : Bits n) :
    join (zeros t) x = intermediate t 0 x := by
  apply bits_ext
  · intro i
    rw [join_left]
    change false = if i.val < 0 then _ else if i.val < t+0 then false else _
    simp only [not_lt_zero,if_false,Nat.add_zero,if_pos i.isLt]
  · intro i
    rw [join_right]
    change x i = if t+i.val < 0 then _ else if t+i.val < t+0 then false else peek x (t+i.val-t)
    simp [peek,i.isLt]

theorem final (t : ℕ) (x : Bits n) :
    intermediate t n x = Reach.leading (t+n) x := by
  funext i
  unfold intermediate Reach.leading peek
  split_ifs <;> first | rfl | omega

theorem update (ht : 0 < t) (x : Bits n) (i : Fin n) :
    intermediate t i.val x ∘ Equiv.swap (front t i) (back t i) =
      intermediate t (i.val+1) x := by
  funext v
  rw [Function.comp_apply]
  by_cases h : v = front t i
  · subst v
    rw [Equiv.swap_apply_left]
    simp [intermediate,front,back]
  by_cases h' : v = back t i
  · subst v
    rw [Equiv.swap_apply_right]
    simp [intermediate,front,back,ht,show ¬t+i.val < i.val+1 by omega]
  rw [Equiv.swap_apply_of_ne_of_ne h h']
  have h₀ : v.val ≠ i.val := fun he => h (Fin.ext he)
  have h₁ : v.val ≠ t+i.val := fun he => h' (Fin.ext he)
  simp only [intermediate]
  split_ifs <;> first | rfl | omega

theorem pull_run (ht : 0 < t) (x : Bits n) (j : ℕ) (hj : j ≤ n) :
    run (pull t n j hj) (ket (join (zeros t) x)) = ket (intermediate t j x) := by
  induction j with
  | zero => rw [initial]; rfl
  | succ j ih =>
    rw [pull,run_append,ih,switch_basis]
    exact congrArg ket (update ht x (⟨j,hj⟩ : Fin n))

theorem pull_length (ht : 0 < t) (hj : j ≤ n) :
    (pull t n j hj).length = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pull,List.length_append,ih,switchWires,dif_neg (different ht _)]
    rfl

def shift (t n : ℕ) := pull t n n le_rfl

theorem shift_run (ht : 0 < t) (v : Space n) :
    run (shift t n) (slot (turn (flat t n)) (zeros t) v) =
      ReachPad (Nat.le_add_left n t) v := by
  have e (x : Bits n) : run (shift t n) (slot (turn (flat t n)) (zeros t) (ket x)) =
      ReachPad (Nat.le_add_left n t) (ket x) := by
    rw [slot_ket,pack_turn,shift]
    change run (pull t n n le_rfl) (ket (join (zeros t) x)) = _
    rw [pull_run ht,final,ReachPad_ket]
    rfl
  rw [← expand v]
  simp only [map_sum,map_smul,e]

def drop (k : ℕ) : Circuit (wires k) := shift (registers k) (after k)

theorem drop_length (k : ℕ) : (drop k).length = after k :=
  pull_length (show 0 < registers k by unfold registers; omega) le_rfl

theorem drop_run (x : Vec (k+1)) :
    run (drop k) (goal k x) = ReachPad (Nat.le_add_left (after k) (registers k)) (fourier (k+1) x) := by
  change run (shift (registers k) (after k)) (slot (turn (flat (registers k) (after k)))
    (SmallErase.blank k) (fourier (k+1) x)) = _
  rw [SmallDigits.blank_zero]
  exact shift_run (by unfold registers; omega) _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Place
section

/-! # A.7. Change the active addresses directly in a Definition 2.1 stream -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform
open Model SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

open TMAdjointGate (Entry raw large fast_raw)
open TMList (Rows)
open SKInput (Slot)
open EffectiveLibraryOutput (heading)

def reroute (f : ℕ → ℕ) (e : Entry) : Tape :=
  (if large e then [Γ'.bra] ++ unsigned 2 ++
      (unsigned (f (TMParse.wire e.g 0)) ++ unsigned (f (TMParse.wire e.g 1)))
    else [Γ'.bra] ++ unsigned 1 ++ unsigned (f (TMParse.wire e.g 0))) ++
    code e.A ++ [Γ'.ket]

theorem reroute_fast {α : Type} [Data α] {f : α → ℕ → ℕ}
    (hf : Fast (fun z : α × ℕ => f z.1 z.2)) :
    Fast (fun z : α × Entry => reroute (f z.1) z.2) := by
  let h := fast_id (α:=α × Entry)
  have he := fast_raw.comp h.snd
  have h₀ := fast_unsigned.comp (hf.comp (h.fst.pair he.snd.fst))
  have h₁ := fast_unsigned.comp (hf.comp (h.fst.pair he.snd.snd.fst))
  have hb := he.fst.branch (cat (fast_const ([Γ'.bra] ++ unsigned 2)) (cat h₀ h₁))
    (cat (fast_const ([Γ'.bra] ++ unsigned 1)) h₀)
  exact cat (cat hb he.snd.snd.snd) (fast_const [Γ'.ket])

theorem rewired (L : Layout N n t) (f : ℕ → ℕ) (hf : ∀ i : Fin n, (L (.inl i)).val = f i.val)
    (g : Gate n) (a : ℕ) (ha : a < g.active) :
    TMParse.wire (placeGate L g) a = f (TMParse.wire g a) := by
  let i : Fin g.active := ⟨a,ha⟩
  change TMParse.wire (placeGate L g) i.val = f (TMParse.wire g i.val)
  rw [TMParse.wire_valid g i,TMParse.wire_valid (placeGate L g) i]
  exact hf (g.wires (.inl i))

theorem placed_record (L : Layout N n t) (f : ℕ → ℕ) (hf : ∀ i : Fin n, (L (.inl i)).val = f i.val)
    (s : Slot n) (p : ℕ) :
    Describes p (placeGate L s.g) (reroute f (TMAdjoint.packet s p)) := by
  refine ⟨s.read p,s.acc p,?_⟩
  rw [TMMatrix.record_eq (placeGate L s.g) (s.read p)]
  change (if decide (s.g.active = 2) then [Γ'.bra] ++ unsigned 2 ++
      (unsigned (f (TMParse.wire s.g 0)) ++ unsigned (f (TMParse.wire s.g 1)))
    else [Γ'.bra] ++ unsigned 1 ++ unsigned (f (TMParse.wire s.g 0))) ++
      code (s.read p) ++ [Γ'.ket] = _
  rcases s.g.arity with h|h
  · rw [if_neg (by simp [h]),(TMParse.one_heading (placeGate L s.g) h).1,
      rewired L f hf s.g 0 (by omega)]
    rfl
  · rw [if_pos (by simp [h]),TMParse.two_heading (placeGate L s.g) h,
      rewired L f hf s.g 0 (by omega),rewired L f hf s.g 1 (by omega)]
    rfl

theorem placed_list (L : Layout N n t) (f : ℕ → ℕ) (hf : ∀ i : Fin n, (L (.inl i)).val = f i.val)
    (S : List (Slot n)) (p : ℕ) :
    List.Forall₂ (Describes p) (place L (S.map Slot.g))
      ((TMAdjoint.rows S p).2.vals.map (reroute f)) := by
  induction S with
  | nil => exact .nil
  | cons s S ih => exact .cons (placed_record L f hf s p) ih

variable {ι α : Type} {params : Encoding ι Bool}
  {w u a : ι → ℕ} {C : ∀ i, Circuit (w i)}

theorem uniform_place [Data α] (hC : Uniform params w C) (L : ∀ i, Layout (u i) (w i) (a i))
    (param : ι → α) (f : α → ℕ → ℕ) (hf : Fast (fun z : α × ℕ => f z.1 z.2))
    (he : ∀ i j, (L i (.inl j)).val = f (param i) j.val)
    (hu : Writes (charge params C) (query params) (fun q => unsigned (u q.1)))
    (hp : Writes (charge params C) (query params) (fun q => code (param q.1))) :
    Uniform params u (fun i => place (L i) (C i)) := by
  obtain ⟨S,hS,h⟩ := SKInput.input C hC
  have hi := TMParse.split_writes (N:=fun q : ι × ℕ => w q.1)
    (fun q => S q.1) Prod.snd h
  have ht : Writes (charge params C) (query params)
      (fun q => code (TMAdjoint.rows (S q.1) q.2)) :=
    TMList.writes_congr hi (fun _ => TMAdjoint.code_rows _ _)
  have hb := (fast_id (α:=ℕ × Rows Entry)).snd.apply
    (u:=fun q : ι × ℕ => TMAdjoint.rows (S q.1) q.2) ht
  let tag := fun q : ι × ℕ => (param q.1,(TMAdjoint.rows (S q.1) q.2).2)
  have hx : Writes (charge params C) (query params) (fun q => code (tag q)) :=
    EffectiveLibraryInteger.tuple (f:=fun q : ι × ℕ => param q.1)
      (g:=fun q => (TMAdjoint.rows (S q.1) q.2).2) hp hb
  have hz := (TMList.fast_emit (reroute_fast (f:=f) hf)).apply (u:=tag) hx
  have eq : charge params (width:=u) (fun i => place (L i) (C i)) = charge params C := by
    funext i
    simp only [charge,place_length]
  apply (uniform_iff _ _).mpr
  refine ⟨fun q => unsigned (u q.1) ++ (tag q).2.vals.flatMap (reroute (f (tag q).1)),?_,?_⟩
  · rw [eq]
    exact hu.append hz
  · intro q
    refine ⟨(tag q).2.vals.map (reroute (f (tag q).1)),?_,?_⟩
    · dsimp only
      rw [← hS q.1]
      exact placed_list _ _ (he q.1) _ _
    · simp only [List.flatMap_def]

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Acts Unary
section

/-! The one-letter Hecke matrix is independent of the deformation.  Its
single diagonal entry equals the ordinary character at every positive
parameter.  This fixes the phase on different lengths simultaneously. -/
set_option autoImplicit false
set_option maxHeartbeats 330000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Tableaux HeckeEncoding HeckeTensor Matrix
open CutWidthProjection (Inputs)
open HeckeCharacter (realization)
open scoped Classical
variable {M d w k : ℕ} {t : ℝ}

theorem unary_tableau {s : Shape k} (hs : height s ≤ 1) (P Q : SYT s) : P = Q := by
  have e : P.val.symm = Q.val.symm := by
    apply Equiv.ext
    intro j
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext ((RectOne.row_zero hs P j).trans (RectOne.row_zero hs Q j).symm)
    · exact (RectOne.column_index hs P j).trans (RectOne.column_index hs Q j).symm
  exact Subtype.ext (congrArg Equiv.symm e)

theorem unary_block {s : Shape k} (hs : height s ≤ 1) (ht : 0 < t) (P Q : SYT s) :
    (realization k 1).L t (unit P Q) = (realization k 1).L 1 (unit P Q) := by
  rw [unary_tableau hs Q P]
  have h := ((realization k 1).ordinary_trace ht P).trans
    ((realization k 1).ordinary_trace zero_lt_one P).symm
  apply Matrix.ext
  intro x y
  rw [Subsingleton.elim y x]
  rw [Matrix.trace,Matrix.trace,Fintype.sum_subsingleton _ x,Fintype.sum_subsingleton _ x] at h
  exact h

theorem unary_encode (k : ℕ) (ht : 0 < t) :
    HeckeFactor.encode k 1 t = HeckeFactor.encode k 1 1 := by
  have e : principal t 1 = principal 1 1 := by
    funext i
    rw [principal,principal,show i.val = 0 by omega,pow_zero,pow_zero]
  apply Matrix.ext
  intro x q
  simp only [HeckeFactor.encode,W,Matrix.of_apply,e,unary_block q.1.property ht q.2.1 q.2.2]

theorem unary_column (hd : 1 ≤ 1) (ht : 0 < t) :
    AppendPort.column (M:=M) (v:=w) hd t = AppendPort.column hd 1 := by
  funext x
  simp only [AppendPort.column,unary_encode x.1.val ht]

theorem vacuum_column (hd : 1 ≤ d) (t : ℝ) :
    AppendPort.column (M:=0) (v:=w) hd t = AppendPort.column hd 1 := by
  funext x
  exact InteractionLayerLength.empty_column hd t x
    (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ x.1.isLt))

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Length Route
section

/-! The single-sector wire change on the actual two padded words.
The site enumeration is the one used by the rotation compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLength
open Model BitCircuit NandCompiler RoutingCircuit
open PrefixCoordinates (β Sites)
open QuerySegmentsRotation (source)
open Tableaux (Word)
open AlphabetMask (Pair)
open RowRecursionBoundary (body)
open LabelRankBits (const)
open FisherParallel (Raw)
open RectRegisters (A)
variable {M d : ℕ}

def pad (hd : 1 ≤ d) (k : Fin (M+1)) (x : Word k.val d) :=
  (k,body hd M ⟨k.val,x⟩)

theorem pad_code (hd : 1 ≤ d) (k : Fin (M+1)) (x : Word k.val d) :
    code (pad hd k x) = RectOne.variableWord hd k x := by
  have a := RowRecursionBoundary.entry_code hd M ⟨k.val,x⟩ (Nat.le_of_lt_succ k.isLt)
  rw [RowRecursionBoundary.entry,RectOne.pair_code,
    RowRecursionBoundary.head_code M k.val (Nat.le_of_lt_succ k.isLt)] at a
  rw [pad,RectOne.pair_code]
  exact a

def port (hd : 1 ≤ d) (k : Fin (M+1)) (x : Pair k.val d) :=
  (pad hd k x.1,pad hd k x.2)

def seq (k : ℕ) (x : Pair k d) :=
  ((⟨zeros _⟩ : Raw 0), (β k d).symm x ∘ source k)

theorem seq_index {k : ℕ} (x : Pair k d) (b : Bool) (i : Fin k) :
    (seq k x).2 ((source k).symm (b,i)) = (if b then x.2 else x.1) i := by
  simp only [seq,Function.comp_apply,Equiv.apply_symm_apply]
  cases b <;> rfl

theorem make_port (hd : 1 ≤ d) (k : Fin (M+1)) :
    From (seq (d:=d) k.val) (port hd k) ((2+M*2)+(2+M*2)) := by
  let a := seq (d:=d) k.val
  have f (b : Bool) : From a (fun x => pad hd k (if b then x.2 else x.1)) (2+M*2) := by
    unfold pad
    apply From.pair (const a k)
    apply From.tab
    intro i
    by_cases hi : i.val < k.val
    · have e := (From.self a).snd.get ((source k.val).symm (b,⟨i.val,hi⟩))
      simp only [a,seq_index] at e
      simpa only [body,dif_pos hi] using! e.weaken (by decide : 0 ≤ 2)
    · simp only [body,dif_neg hi]
      exact const _ _
  exact (f false).pair (f true)

theorem take_port (hd : 1 ≤ d) (k : Fin (M+1)) :
    From (port hd k) (seq k.val) (2+0) := by
  unfold seq
  apply From.pair (const _ _)
  apply From.wires
  intro j
  obtain ⟨⟨b,i⟩,rfl⟩ := (source k.val).symm.surjective j
  have h := From.self (port hd k)
  let p := Fin.castLE (Nat.le_of_lt_succ k.isLt) i
  simp only [Function.comp_apply,Equiv.apply_symm_apply]
  cases b
  · have e := h.fst.snd.get p
    simpa only [port,pad,body,p,Fin.val_castLE,dif_pos i.isLt] using! e
  · have e := h.snd.snd.get p
    simpa only [port,pad,body,p,Fin.val_castLE,dif_pos i.isLt] using! e

def adaptFee (M d k : ℕ) :=
  192*((2+0)+((2+M*2)+(2+M*2))) +
    3*((A M d + A M d) + (0 + width (Word (2*k) d)))

theorem adapt (hd : 1 ≤ d) (k : Fin (M+1)) :
    Reach (fun x => ket (code (port hd k x))) (fun x => ket (code (seq k.val x)))
      (adaptFee M d k.val) :=
  Reach.of_from (take_port hd k) (make_port hd k)

end FourierSchur.InteractionLayerLength

end
end

-- Row Recursion Boundary Decode
section

/-! Algorithm 5.2, line 5. Decode the projected boundary while preserving
all spectator wires, using the inverse of the actual rectangular encoder.
The width hypothesis is on the tableau support, not inferred from length. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionBoundary
open Model NandCompiler RectShift RectRegisters CutWidthProjection
open AppendPort (column Change label)
open GateBounds (narrow)
variable {M N d v w a : ℕ} {t g δ : ℝ}

def fit (q : Inputs M d v) : Inputs (d*v) d v :=
  ⟨⟨q.1.val,Nat.lt_succ_of_le (length_le q.2.val q.2.property)⟩, q.2⟩

abbrev Basis (M d v : ℕ) :=
  Σ q : Inputs M d v, AlphabetMask.Pair q.1.val d

def fstWord (i : Basis M d v) : Token d := ⟨i.1.1.val, i.2.1⟩
def sndWord (i : Basis M d v) : Token d := ⟨i.1.1.val, i.2.2⟩

theorem columns (M v : ℕ) (hd : 1 ≤ d) (t : ℝ) :
    Move (column (M:=M) (v:=v) hd t) (fun q => column hd t (fit q))
      (price M (d*v) d) 0 := by
  have hm (i : Basis M d v) : i.1.1.val ≤ M := Nat.le_of_lt_succ i.1.1.isLt
  have hn (i : Basis M d v) : i.1.1.val ≤ d*v := length_le i.1.2.val i.1.2.property
  have h := exact_move (repack hd (fstWord (M:=M) (v:=v)) sndWord hm hm hn hn)
  have y := h.superpose (J:=fun q : Inputs M d v => AlphabetMask.Pair q.1.val d)
    (fun q z => ⟨q,z⟩) (fun q z => HeckeFactor.encode q.1.val d t z q.2.val)
  simp only [Fintype.sum_prod_type] at y
  exact y

theorem narrow_to_boundary (hvw : v ≤ w) (h : (narrow Main.data N w).has g δ) :
    (narrow Main.data N v).has g δ := by
  obtain ⟨a,C,hg,h⟩ := h
  refine ⟨a,C,hg,?_⟩
  rintro u z ⟨x,hx,hu,hz⟩
  exact h u z ⟨x,fun i hi => hx i (fun he => hi (he.trans hvw)),hu,hz⟩

def path (q : Inputs M d v) : Bits (W (d*v)) := RectEncoder.input (label (fit q))

/-- Unconditional for undeformed boundary words except for the Fourier
subroutine explicitly charged in Lemma 5.5. -/
theorem decode_one (A B : ℝ) (hA : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {M d v w : ℕ} {L g : ℝ}, ∀ hd : 1 ≤ d, 1 ≤ v → v ≤ w →
    1 ≤ L → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    (narrow Main.data (d*v) w).has g (Real.exp (-(A*L))/80) →
      Move (column (M:=M) (v:=v) hd 1) (fun q => ket (path q))
        (price M (d*v) d + (3*g+C*(d*v:ℕ)*L^c)) (Real.exp (-(A*L))) := by
  obtain ⟨C,c,h⟩ := RectEncoder.exponential A B hA
  refine ⟨C,c,?_⟩
  intro M d v w L g hd hv hvw hL hN hf
  have h1 := (h rfl hd hv hL hN (narrow_to_boundary hvw hf)).symm.reindex
    (fun q : Inputs M d v => label (fit q))
  have h0 := columns M v hd 1
  rw [AppendPort.column_one (M:=d*v) (v:=v) hd] at h0
  simpa only [zero_add,path] using h0.trans h1

/-- Only the specified basis change and recursive QFT are external calls.
The conversion between capacities uses clean work wires and zero error. -/
theorem decode (A B : ℝ) (hA : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {M d v w : ℕ} {L g t G δ : ℝ}, ∀ hd : 1 ≤ d, 1 ≤ v → v ≤ w →
    1 ≤ L → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    Change (d*v) d v hd t G δ →
    (narrow Main.data (d*v) w).has g (Real.exp (-(A*L))/80) →
      Move (column (M:=M) (v:=v) hd t) (fun q => ket (path q))
        (price M (d*v) d + G + (3*g+C*(d*v:ℕ)*L^c))
        (δ + Real.exp (-(A*L))) := by
  obtain ⟨C,c,h⟩ := RectEncoder.exponential A B hA
  refine ⟨C,c,?_⟩
  intro M d v w L g t G δ hd hv hvw hL hN hc hf
  have h1 := (h rfl hd hv hL hN (narrow_to_boundary hvw hf)).symm.reindex
    (fun q : Inputs M d v => label (fit q))
  unfold Change at hc
  have h0 := (columns M v hd t).trans (hc.symm.reindex (fit (M:=M)))
  simpa only [zero_add,path] using h0.trans h1

theorem masked {X : Type} (hd : 1 ≤ d) (e : X → Inputs M d v) (z : X → Bits a)
    (hδ : 0 ≤ δ) (h : Move (column hd t) (fun q : Inputs M d v => ket (path q)) g δ) :
    Move (fun x => front (z x) (column hd t (e x)))
      (fun x => ket (join (z x) (path (e x)))) g δ := by
  simpa only [front_ket] using (h.reindex e).left hδ z

/-- Includes all active word slots, output registers and intermediate work
wires. The size estimate applies to a boundary whose area fits in M. -/
theorem price_bound (hM : 1 ≤ M) (hN : N ≤ M) (hd : d ≤ M) :
    price M N d ≤ 3200*M*(Nat.clog 2 (M+1)+1) := by
  have widths (n : ℕ) : A n d = Nat.clog 2 (n+1) + n * Nat.clog 2 d := by
    change BitCircuit.width (Fin (n+1)) + BitCircuit.width (Fin n → Fin d) = _
    rw [BitCircuit.width_function,Fintype.card_fin]
    rfl
  let b := Nat.clog 2 (M+1)
  have h1 : Nat.clog 2 (N+1) ≤ b := Nat.clog_mono_right 2 (by omega)
  have h2 : Nat.clog 2 d ≤ b := Nat.clog_mono_right 2 (by omega)
  have h3 : b ≤ M*b := Nat.le_mul_of_pos_left _ hM
  have h4 : N * Nat.clog 2 d ≤ M*b := Nat.mul_le_mul hN h2
  have h5 : M * Nat.clog 2 d ≤ M*b := Nat.mul_le_mul_left M h2
  unfold price fee
  rw [widths,widths,Nat.mul_assoc 3200, Nat.mul_add M, Nat.mul_one]
  unfold b at *
  omega

end FourierSchur.RowRecursionBoundary

end
end

-- Recursion Node Resize
section

/-! Algorithm 5.1. Relabel an entire rectangular encoder at its capped
capacity. No wires change when passing from a root cap to a parent cap
whose area dominates that of the child. -/
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNodeResize
open Model NandCompiler RectShift CutWidthProjection
open AppendPort (label)
open RowRecursionChild (Encoder cap)
variable {m M N c s w v : ℕ} {g δ : ℝ} {hs : 1 ≤ s} {hc : 1 ≤ c}

def asInput (q : RectEncoder.Label M s w) : Inputs M s w :=
  ⟨q.val.1,⟨⟨q.val.2.1,q.property.1⟩,q.val.2.2⟩,q.property.2⟩

/-- Neither side loses any tableau, length, shape or coordinate. -/
def labels (M s w : ℕ) : Inputs M s w ≃ RectEncoder.Label M s w where
  toFun := label
  invFun := asInput
  left_inv _ := rfl
  right_inv _ := rfl

theorem to_encoder (hm : M = min m (s*w))
    (hx : Move (fun x : Inputs M s w => ket (RectEncoder.input (label x)))
      (fun x => RectEncoder.output hs (label x)) g δ) :
    Encoder m s w hs g δ := by
  subst M
  exact hx.reindex asInput

theorem from_encoder (hm : M = min m (s*w)) (hx : Encoder m s w hs g δ) :
    Move (fun x : Inputs M s w => ket (RectEncoder.input (label x)))
      (fun x => RectEncoder.output hs (label x)) g δ := by
  subst M
  unfold Encoder at hx
  exact hx.reindex label

theorem child_cap (hm : M = min m (s*w)) (h : c*v ≤ s*w) :
    cap M c v = cap m c v := by
  rw [hm,cap,cap,min_assoc,min_eq_right h]

theorem child_size (hm : M = min m (s*w)) (h : c*v ≤ s*w)
    (hn : N = min m (c*v)) : N = min M (c*v) :=
  hn.trans (child_cap hm h).symm

/-- A supplied child uses precisely the same physical register widths
and the same circuit under either ambient cap. -/
theorem rebase (hm : M = min m (s*w)) (h : c*v ≤ s*w) :
    Encoder M c v hc g δ ↔ Encoder m c v hc g δ := by
  unfold Encoder
  rw [child_cap hm h]

theorem child_encoder (hm : M = min m (s*w)) (h : c*v ≤ s*w)
    (hn : N = min m (c*v))
    (hx : Move (fun x : Inputs N c v => ket (RectEncoder.input (label x)))
      (fun x => RectEncoder.output hc (label x)) g δ) :
    Encoder M c v hc g δ :=
  to_encoder (child_size hm h hn) hx

end FourierSchur.RecursionNodeResize

end
end

-- Row Recursion Clock
section

/-! Algorithm 5.2. Keep the full and upper clocks, sparse lower paths and
both masks through the length test. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursion
open Model BitCircuit NandCompiler AlphabetMask AppendInsert
open RowRecursionSplit (marks)
open AppendRoute (digit_val)
variable {M r d k : ℕ}

theorem same_mask {j : Fin (k+1)} {a b : Mask k r j.val}
    (hk : k ≤ M) (hd : r+d ≤ 2*M) (he : marks M d a = marks M d b) :
    a = b := by
  have e : merge (low r 1) (⟨j,a,fun _ => 0⟩ : Packed k r 1) =
      merge (low r 1) (⟨j,b,fun _ => 0⟩ : Packed k r 1) := by
    funext i
    have hi := congrArg Fin.val (congrFun he (Fin.castLE hk i))
    simp only [marks,Fin.val_castLE,dif_pos i.isLt] at hi
    change Sum.elim (Fin.castAdd 1) (fun _ => Fin.natAdd r (0 : Fin 1)) (a.val i) =
      Sum.elim (Fin.castAdd 1) (fun _ => Fin.natAdd r (0 : Fin 1)) (b.val i)
    have hdg (x : Fin r) := digit_val (M:=M) (x:=d+x.val+1) (by omega)
    cases ha : a.val i <;> cases hb : b.val i <;>
      simp only [ha,hb,Sum.elim_inl,Sum.elim_inr,hdg,Fin.val_zero] at hi ⊢
    · congr 1
      apply Fin.ext
      omega
    · omega
    · omega
  have h := merge_injective _ e
  exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h).2)

def lowerClock (x : Key M) := (x.1,lowerReg x)

theorem lowerClock_inj : Function.Injective (lowerClock (M:=M)) := by
  rintro ⟨k,x⟩ ⟨l,y⟩ e
  have hkl : k = l := congrArg Prod.fst e
  subst l
  have h : x = y := by
    funext a i
    have f : record (M:=M) ⟨k,x⟩ a = record (M:=M) ⟨k,y⟩ a := by
      cases a
      · exact congrArg (fun p => p.2.1) e
      · exact congrArg (fun p => p.2.2) e
    have hi := congrArg Fin.val (congrFun f (Fin.castLE (Nat.le_of_lt_succ k.isLt) i))
    simp only [record,Fin.val_castLE,dif_pos i.isLt] at hi
    rw [digit_val (by omega),digit_val (by omega)] at hi
    exact Fin.ext hi
  subst y
  rfl

abbrev TagReg (M : ℕ) := (Fin (M+1) × Bus M) × Fin (M+1) × Bus M

def clocks (i : Upper M r d) : TagReg M :=
  (lowerClock i.1, i.2.1, marks M d i.2.2.1.2.1, marks M d i.2.2.1.2.2)

def lengthField (i : Upper M r d) : Fin (M+1) :=
  ⟨len i,lt_of_le_of_lt (Nat.le_of_lt_succ i.2.2.1.1.isLt) i.2.1.isLt⟩

def contents (i : Upper M r d) : Words2 M d :=
  (⟨lengthField i, i.2.2.2.1⟩,⟨lengthField i, i.2.2.2.2⟩)

theorem unpack_inj (hd : r+d ≤ 2*M) :
    Function.Injective (fun i : Upper M r d => (clocks i,contents i)) := by
  rintro ⟨s,k,⟨m,a,b⟩,x,y⟩ ⟨t,l,⟨n,c,e⟩,u,v⟩ eq
  have hst : s = t := lowerClock_inj (congrArg (fun z => z.1.1) eq)
  subst t
  have hkl : k = l := congrArg (fun z => z.1.2.1) eq
  subst l
  have hmn : m = n := Fin.ext (congrArg (fun z => z.2.1.1.val) eq)
  subst n
  have ha : a = c := same_mask (j:=m) (Nat.le_of_lt_succ k.isLt) hd
    (congrArg (fun z => z.1.2.2.1) eq)
  have hb : b = e := same_mask (j:=m) (Nat.le_of_lt_succ k.isLt) hd
    (congrArg (fun z => z.1.2.2.2) eq)
  subst c
  subst e
  have hx' := congrArg (fun z => z.2.1) eq
  have hy' := congrArg (fun z => z.2.2) eq
  simp only [contents] at hx' hy'
  have hx : x = u := eq_of_heq (Sigma.mk.inj hx').2
  have hy : y = v := eq_of_heq (Sigma.mk.inj hy').2
  subst u
  subst v
  rfl

end FourierSchur.RowRecursion

end
end

-- Row Recursion Path Rank
section

/-! The reverse conversion recovers every column by counting earlier
visits to its row. A single stable rank circuit handles all rows. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPath
open Model BitCircuit RoutingCircuit CutWidthProjection
open AppendRoute (Digit Reg path paths encoded size)
open LabelRankBits (widen widen_cost)
open HeckeEncoding (Labels)
open Tableaux (Cell SYT Shape col row)
open BottomSort (rowAt)
open PulseRoute (earlier rank rankCost widthN)
variable {M N d v k : ℕ} {s : Shape k}

theorem before_iff (P : SYT s) (a b : Cell s) (hr : row a = row b) :
    P.val a < P.val b ↔ col a < col b := by
  constructor
  · intro h
    by_contra! hh
    exact (not_le.mpr h) (P.property.monotone (show b ≤ a from ⟨hr.symm.le,hh⟩))
  · intro h
    exact P.property (lt_of_le_not_ge (show a ≤ b from ⟨hr.le,h.le⟩)
      (fun hba => (not_le.mpr h) hba.2))

theorem column_visit (P : SYT s) (u : Fin k) :
    (Finset.univ.filter fun j => j < u ∧ rowAt P j = rowAt P u).card =
      (col (P.val.symm u)).val := by
  rw [← Finset.card_range (col (P.val.symm u)).val]
  refine Finset.card_bij (fun i _ => (col (P.val.symm i)).val) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hl,hr⟩ := (Finset.mem_filter.mp hi).2
    apply Finset.mem_range.mpr
    apply (before_iff P _ _ (Fin.ext hr)).mp
    simpa only [Equiv.apply_symm_apply] using hl
  · intro i hi j hj e
    apply P.val.symm.injective
    exact Subtype.ext (Prod.ext (Fin.ext ((Finset.mem_filter.mp hi).2.2.trans
      (Finset.mem_filter.mp hj).2.2.symm)) (Fin.ext e))
  · intro j hj
    have h := Finset.mem_range.mp hj
    let b := P.val.symm u
    let c : Fin k := ⟨j,h.trans (col b).isLt⟩
    let a : Cell s := ⟨(row b,c),s.2.2 (show (row b,c) ≤ b.val from ⟨le_rfl,h.le⟩) b.property⟩
    have he : P.val a < u := by
      simpa only [b,Equiv.apply_symm_apply] using (before_iff P a b rfl).mpr h
    refine ⟨P.val a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,?_⟩,?_⟩
    · rw [rowAt,Equiv.symm_apply_apply]
      rfl
    · rw [Equiv.symm_apply_apply]

def symbols (x : Reg M) := fun j => widen (x j)
def ordinals (x : Reg M) := rank (symbols x)

theorem ordinals_path (hc : d ≤ 2*M) (hk : k ≤ M) (p : Labels k d)
    (b : Bool) (u : Fin k) :
    (ordinals (path M p b) (Fin.castLE hk u)).val =
      (col ((PathMarginals.turn b p).2.1.val.symm u)).val := by
  let x := symbols (path M p b)
  change (earlier x (Fin.castLE hk u)).card = _
  rw [← column_visit]
  symm
  have spec (j : Fin k) : (x (Fin.castLE hk j)).val =
      rowAt (PathMarginals.turn b p).2.1 j + 1 :=
    path_at hc p b (Fin.castLE hk j) j.isLt
  have match_row (j : Fin k) :
      x (Fin.castLE hk j) = x (Fin.castLE hk u) ↔
        rowAt (PathMarginals.turn b p).2.1 j = rowAt (PathMarginals.turn b p).2.1 u := by
    rw [← Fin.val_inj,spec,spec,Nat.add_right_cancel_iff]
  refine Finset.card_bij (fun j _ => Fin.castLE hk j) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hl,hr⟩ := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl,(match_row j).mpr hr⟩
  · exact fun _ _ _ _ e => Fin.ext (congrArg (Fin.val (n:=M)) e)
  · intro i hi
    obtain ⟨hl,hr⟩ := (Finset.mem_filter.mp hi).2
    let j : Fin k := ⟨i.val,lt_trans hl u.isLt⟩
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl,(match_row j).mp hr⟩,rfl⟩

def rankFee (M : ℕ) := rankCost (size M) M

theorem rank_from {X : Type} (x : X → Reg M) :
    From x (fun i => ordinals (x i)) (rankFee M) := by
  have h : From x (fun i => symbols (x i)) 0 :=
    From.wires fun j => ((From.self x).get j).map (widen_cost _)
  simpa only [Nat.zero_add] using! h.trans
    ((PulseRoute.rank_cost (size M) M).restrict (fun i => symbols (x i)))

end FourierSchur.RowRecursionPath

end
end

-- Discrete Gaussian Error Cell
section

/-! Evaluation of the cell integral using only real rational operations on
the discretized parameter. The common positive prefactor stays outside. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FourierSchur.DiscreteGaussianError
open Grid GridGaussian GridWindow MeasureTheory Finset Polynomial
open DiscreteGaussianArithmetic
open scoped Real

def theta (c : ℕ) : ℝ := piHat (2*c+16) + tolerance (2*c+16)

theorem safe_theta (c : ℕ) : Safe c (theta c) := by
  obtain ⟨hl,hu⟩ := abs_le.mp (pi_error (2*c+16))
  unfold Safe theta tolerance
  constructor <;> linarith only [hl,hu]

def prefactor (c : ℕ) : ℝ := √(spacing (2^(2*c))) / √(√π)

def monomial (q : ℝ) (j : ℕ) (x : ℝ) :=
  (-q / π / 2)^j / j.factorial * x^(2*j)

theorem monomial_integral (c : ℕ) (q : ℝ) (t : ℤ) (j : ℕ) :
    (∫ x in cell (spacing (2^(2*c))) t, monomial q j x) =
    spacing (2^(2*c)) * (term c j q *
      (((t:ℝ)+1)^(2*j+1) - (t:ℝ)^(2*j+1))) := by
  let h := spacing (2^(2*c))
  have hh : 0 < h := spacing_pos _
  have hs : (-q / π / 2) * h^2 = -q / 2^(2*c) := by
    unfold h spacing
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    field_simp
  unfold cell monomial term
  rw [integral_const_mul, ← intervalIntegral.integral_of_le
    (show (t:ℝ)*h ≤ t*h+h by linarith only [hh]), integral_pow]
  rw [show (t:ℝ)*h+h = (t+1)*h by ring, mul_pow, mul_pow (t:ℝ), ← hs,
      mul_pow (-q / π / 2),pow_succ h, pow_mul h]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  unfold h
  ring

theorem truncated_sum (c : ℕ) {q : ℝ} (hq : Safe c q) (x : ℝ) :
    truncated c q x = (√(√π):ℂ)⁻¹ *
      ((∑ j ∈ range (terms (c+4) 0), monomial q j x : ℝ) : ℂ) := by
  rw [truncated, linePolynomial, eval_mul,eval_C,gaussian_eval,Complex.ofReal_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  have hs : -(√(q/π) * x)^2 / 2 = (-q / π / 2)*x^2 := by
    rw [mul_pow,Real.sq_sqrt (div_nonneg (Real.pi_pos.le.trans hq.1) Real.pi_pos.le)]
    ring
  rw [hs, monomial, pow_mul]
  push_cast
  ring

theorem cell_integral (c : ℕ) {q : ℝ} (hq : Safe c q) (t : ℤ) :
    (√(spacing (2^(2*c))):ℂ)⁻¹ *
      (∫ x in cell (spacing (2^(2*c))) t, truncated c q x) =
      ((prefactor c * (shape c q).eval (t:ℝ) : ℝ):ℂ) := by
  let h := spacing (2^(2*c))
  have hi (i : ℕ) (_ : i ∈ range (terms (c+4) 0)) :
      IntegrableOn (monomial q i) (cell h t) := by
    have ht : Continuous (monomial q i) := by unfold monomial; fun_prop
    exact ht.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have ht : (∫ x in cell h t, ∑ i ∈ range (terms (c+4) 0), monomial q i x) =
      h * (shape c q).eval (t:ℝ) := by
    rw [integral_finsetSum _ hi,shape_eval,Finset.mul_sum]
    exact sum_congr rfl (fun i _ => monomial_integral c q t i)
  simp_rw [truncated_sum c hq]
  rw [integral_const_mul,integral_complex_ofReal,ht,prefactor]
  have hh : 0 < h := spacing_pos _
  have he : (√h)⁻¹ * ((√(√π))⁻¹ * (h * (shape c q).eval (t:ℝ))) =
      √h/√(√π) * (shape c q).eval (t:ℝ) := by
    field_simp
    rw [Real.sq_sqrt hh.le]
  exact_mod_cast he

end FourierSchur.DiscreteGaussianError

end
end

-- Discrete Gaussian Match Window
section

/-! Pure characters for a short uniform register followed by sign extension. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.DiscreteGaussianMatch
open Model BinaryQFT Grid DiscreteGaussianError
open FlagFourier (coeff)
open scoped Classical Real

def character (c n : ℕ) (x : Bits n) : ℂ :=
  if -(2:ℤ)^(width c-1) ≤ signed (label n x) ∧ signed (label n x) < 2^(width c-1)
  then coeff (width c) else 0

theorem character_eq (c w l : ℕ) (hw : width c = w+2) (y : Bits (w+2+l)) :
    character c (w+2+l) y =
      if ∃ x : Bits (w+2), signExtend x l = y then coeff (w+2) else 0 := by
  have h : (-(2:ℤ)^(w+1) ≤ signed (label _ y) ∧ signed (label _ y) < 2^(w+1)) ↔
      ∃ x : Bits (w+2), signExtend x l = y := by
    refine ⟨fun h => sign_image y h, ?_⟩
    rintro ⟨x,rfl⟩
    rw [sign_extension]
    have hn : Even ((2:ℕ)^(w+2)) := by rw [pow_succ]; exact even_two.mul_left _
    have hm := Finset.mem_image_of_mem (signed (N:=2^(w+2))) (Finset.mem_univ (label _ x))
    rw [signed_image hn, Finset.mem_Ico, show (2:ℕ)^(w+2)/2 = 2^(w+1) by rw [pow_succ]; omega] at hm
    push_cast at hm
    exact hm
  rw [character,hw,show w+2-1 = w+1 by omega]
  exact if_congr h rfl rfl

theorem character_bound (c n : ℕ) (x : Bits n) : ‖character c n x‖ ≤ 1 := by
  unfold character
  split
  · rw [coeff,norm_inv,norm_pow,Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))
  · simp

theorem bitvec_signed {n : ℕ} (hn : 1 ≤ n) (x : Bits n) :
    (GridFlagAux.bitvec n x).toInt = signed (label n x) := by
  rw [signed, label_val, BitVec.toInt_eq_toNat_cond,GridFlagAux.bitvec_toNat]
  have he : 2^n = 2^(n-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [he]
  split <;> split <;> omega

end FourierSchur.DiscreteGaussianMatch

end
end

-- Half Route Circuit
section

/-! Algorithm 5.3, line 8. Reversible halving for the physical word
registers. A failed test retains the old data, including both lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 530000
noncomputable section
namespace FourierSchur.HalfRoute
open Model BitCircuit NandCompiler RoutingCircuit
variable {M d j b : ℕ}

def tagFee (M j d : ℕ) :=
  192*(forwardCost M j d+reverseCost M d)+3*(width (Layout M d)+width (Result M j d))

theorem tagged (M : ℕ) (hj : 2 ≤ j) (h : j ≤ d) :
    Reach (fun x : Ix M d => ket (enc M d (hj.trans h) x))
      (fun x => ket (code (mark hj h (data (hj.trans h) x)))) (tagFee M j d) := by
  have f : From (@data M d (hj.trans h)) (fun x => mark hj h (data (hj.trans h) x))
      (forwardCost M j d) := ⟨_,mark_cost hj h,fun _ => rfl⟩
  have g : From (fun x : Ix M d => mark hj h (data (hj.trans h) x))
      (data (hj.trans h)) (reverseCost M d) := ⟨_,recover_cost h,fun _ => recover_mark hj h _⟩
  exact Reach.of_from f g

def totalFee (M j d : ℕ) :=
  tagFee M j d+ (192*(0+(0+2))+3*(width (Result M j d)+width (Layout M j)))

theorem shrink (M : ℕ) (hj : 2 ≤ j) (h : j ≤ d) :
    Reach (fun x : Ix M j => ket (enc M d (hj.trans h) (extend h x)))
      (fun x => ket (enc M j hj x)) (totalFee M j d) := by
  have e := (tagged M hj h).reindex (extend h)
  simp only [success] at e
  let u := fun x : Ix M j => (data hj x,false,empty M (hj.trans h))
  have f : From u (data hj) 0 := (From.self u).fst
  have g : From (data hj) u (0+2) :=
    (From.self (data hj)).pair (SchurFront.from_const _ (false,empty M (hj.trans h)))
  exact e.trans (Reach.of_from f g)

theorem width_side (M d : ℕ) :
    width (Side M d) = GateBounds.bits (M+1)+M*GateBounds.bits d := by
  rw [width_product,width_function,Fintype.card_fin]
  rfl

theorem charge (hm : 2 ≤ M) (hj : 2 ≤ j) (h : j ≤ d) (hb : d+M ≤ 2^b) :
    totalFee M j d ≤ 200000*M*(b+1) := by
  have h₁ : GateBounds.bits d ≤ b := Nat.clog_le_of_le_pow (by omega)
  have h₂ : GateBounds.bits (M+1) ≤ b := Nat.clog_le_of_le_pow (by omega)
  have h₃ : GateBounds.bits j ≤ b := Nat.clog_le_of_le_pow (by omega)
  have e (t : ℕ) : width (Layout M t) =
      GateBounds.bits (M+1)+M*GateBounds.bits t+
      (GateBounds.bits (M+1)+M*GateBounds.bits t) := by
    show width (Side M t × Side M t) = _
    rw [width_product,width_side]
  have r : width (Result M j d) = width (Layout M j)+(1+width (Layout M d)) := rfl
  unfold totalFee tagFee forwardCost reverseCost flagCost
  rw [r,e,e]
  nlinarith only [hm,Nat.mul_le_mul_left M h₁,Nat.mul_le_mul_left M h₃,
    h₂,Nat.mul_le_mul_right b hm,Nat.zero_le (M*b)]

end FourierSchur.HalfRoute

end
end
