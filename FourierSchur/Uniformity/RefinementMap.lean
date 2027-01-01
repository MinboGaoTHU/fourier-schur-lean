import FourierSchur.Uniformity.PositiveForwardSite
import FourierSchur.CircuitAssembly.StablePrint
import FourierSchur.Uniformity.PositiveVariableMiddleDecode

-- Small Uniform Chronology Refinement Map
section

/-! # Explicit sample and trial ports on the translated-content register -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {N' e : ℕ → ℕ}
variable {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)} {coin : Bool}

def rfBus (z a l : ℕ) := zeroHigh z a (fun i => l+i)

theorem rfBus_safe {l : ℕ} (h : l+a≤N) (hz : z<N) (w : ℕ) : Accepts N w (rfBus z a l) :=
  zeroHigh_safe hz ((seq_at l a).weaken h) _

theorem rfBus_read {l : ℕ} {x : BitVec a}
    (hz : FixedPair v z) (hx : AtBits v l (code x)) (hw : a≤w) :
    Stores v (rfBus z a l) (BitVec.ofNat w x.toNat) := by
  have hh := zeroHigh_stores hz (stores_code.mpr
    (show Reads v (fun i => l+i) (code x) from hx)) w
  have he : x.setWidth w=BitVec.ofNat w x.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth_of_le hw,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
      (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) hw))]
  rw [he] at hh
  exact hh

def rfMapRows (n w a p b : ℕ) :=
  let l := n*w
  let z := sampleWidth l a p
  concatAt 2 firstPair (rfTestRows (z+2) z w n b p (wordAt 0 w)
    (rfBus z a (l+a)) (rfBus z a l) (rfBus z p (l+a+a)) (rfBus z 1 (l+a+a+p)))

def rfMapOut (n w a p b : ℕ) :=
  let l := n*w
  let z := sampleWidth l a p
  rfTestOutput (z+2) z w n b p (rfBus z a l) (rfBus z p (l+a+a)) (rfBus z 1 (l+a+a+p))

theorem rfMap_valid (n a p b : ℕ) (hw : 0<w) :
    Live (sampleWidth (n*w) a p) (2+rfTestPrice n w) (rfMapRows n w a p b) ∧
    rfMapOut n w a p b < sampleWidth (n*w) a p + (2+rfTestPrice n w) := by
  let l := n*w
  let z := sampleWidth l a p
  have hl : 0+n*w≤z+2 := by unfold z sampleWidth l;omega
  have hz : z<z+2 := by omega
  have h := rfTest_safe le_rfl hw (fun r hr => (wordAt_before 0 n w r hr).weaken hl)
    (rfBus_safe (a:=a) (l:=l+a) (by unfold z sampleWidth drawWidth;omega) hz w)
    (rfBus_safe (a:=a) (l:=l) (by unfold z sampleWidth drawWidth;omega) hz w)
    (rfBus_safe (a:=p) (l:=l+a+a) (by unfold z sampleWidth drawWidth;omega) hz w)
    (rfBus_safe (a:=1) (l:=l+a+a+p) (by unfold z sampleWidth drawWidth;omega) hz w) b p
  rw [← Nat.add_assoc]
  exact ⟨concat_safe (firstPair_safe _) h.1,h.2⟩

def rfMap (n a p b : ℕ) (hw : 0<w) : BinaryMap (sampleWidth (n*w) a p) 2 where
  count := 2+rfTestPrice n w
  rows := rfMapRows n w a p b
  out := fun _ => rfMapOut n w a p b
  pos := by decide
  safe := (rfMap_valid n a p b hw).1
  ready := fun _ _ => (rfMap_valid n a p b hw).2
end FourierSchur.SmallUniform

end
end

-- Main Bundle Scale
section

/-! # Exact constant division for splitting a paired symbol -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width Encoding)
open LabelConversion (Packed)
open SmallValid (bits)
open SchurCode (pack)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
variable {l a b w d z p i j r c : ℕ} {f g h e s : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x y : TensorBundle.Data l a} {u₀ : TensorBundle.RowWord l a}

def mbShift (a : ℕ) := bits (a+1)*3
def mbRadix (a : ℕ) := 2^mbShift a
def mbScale (a : ℕ) := mbRadix a / a + 1
def mbWidth (a : ℕ) := mbShift a + mbShift a + 1

theorem mbRadix_bound (a : ℕ) : (a+1)^3 ≤ mbRadix a := by
  rw [mbRadix,mbShift,pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) _) _

theorem mbWidth_pos (a : ℕ) : 0<mbWidth a := Nat.succ_pos _

theorem mbPair_bound (a : ℕ) : (a+1)*a ≤ mbRadix a :=
  le_trans (by nlinarith [Nat.zero_le (a^3)]) (mbRadix_bound a)

theorem mbScale_bound (a : ℕ) : mbScale a ≤ 2*mbRadix a := by
  have h := Nat.div_le_self (mbRadix a) a
  have h' : 0<mbRadix a := by unfold mbRadix; positivity
  unfold mbScale
  omega

theorem mbProduct_bound {z : ℕ} (hz : z<(a+1)*a) : z*mbScale a < 2^mbWidth a := by
  have h₁ : 0<mbRadix a := by unfold mbRadix; positivity
  refine lt_of_le_of_lt (Nat.mul_le_mul_left z (mbScale_bound a)) ?_
  refine lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right (hz.trans_le (mbPair_bound a))
    (show 0<2*mbRadix a by positivity)) ?_
  rw [mbWidth,pow_succ,pow_add,mbRadix]
  ring

theorem mbQuotient (ha : 2≤a) (i : Fin (a+1)) (j : Fin a) :
    (finProdFinEquiv (i,j)).val * mbScale a / 2^mbShift a = i.val := by
  let z := (finProdFinEquiv (i,j)).val
  let R := mbRadix a
  let c := mbScale a
  have ha₀ : 0<a := by omega
  have hr : 0<R := by unfold R mbRadix; positivity
  have hlo : R ≤ a*c := (Nat.lt_mul_div_succ R ha₀).le
  have hup : a*c ≤ R+a := by
    change a*(R/a+1) ≤ _
    rw [Nat.mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le R a) a
  have hz : z=j.val+a*i.val := finProdFinEquiv_apply_val _
  have ht : z*a<R := (Nat.mul_lt_mul_of_pos_right (finProdFinEquiv (i,j)).isLt ha₀).trans_le
    (le_trans (by nlinarith) (mbRadix_bound a))
  change z*c/R=i.val
  refine Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hr).mpr ?_))
    ((Nat.le_div_iff_mul_le hr).mpr ?_)
  · apply (Nat.mul_lt_mul_left ha₀).mp
    have hx : z+1≤a*(i.val+1) := by nlinarith [j.isLt]
    nlinarith only [Nat.mul_le_mul_left z hup,ht,Nat.mul_le_mul_right R hx]
  · nlinarith only [Nat.mul_le_mul_left i.val hlo,congrArg (·*c) hz,Nat.zero_le (j.val*c)]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Connect Trace
section

/-! # Reading component descriptions back from a common-width gate listing -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open NandCompiler (zeros)
open SchurCode (pack)

open SchurSlice (W)
open Control GridFlagAux ShuffleLift
variable {n d m N w b a j k t u z q p : ℕ} {f g h l e : ℕ → ℕ}
variable {n' d' q' a' N' : ℕ → ℕ}

namespace PositiveConnect

theorem empty_print (hf : Fast f) :
    Uniform parameters f (fun _ => []) := by
  let D : ∀ q, Circuit (f q) := fun _ => []
  refine (uniform_iff parameters D).mpr ⟨_, (TMPlaceCore.fast_unsigned.comp hf).apply
    (u:=Prod.fst) (binary_k D), ?_⟩
  intro t
  exact ⟨[],.nil,by simp;rfl⟩

theorem narrow (h : n ≤ N) {c : Circuit n} {rows : List Tape}
    (hr : List.Forall₂ (Describes p) (widen h c) rows) :
    List.Forall₂ (Describes p) c rows := by
  induction c generalizing rows with
  | nil => cases hr;exact .nil
  | cons g c ih =>
    cases hr with
    | cons he hu =>
      refine .cons ?_ (ih hu)
      obtain ⟨A,hA,hg⟩ := he
      refine ⟨A,hA,?_⟩
      rw [hg,TMMatrix.record_eq g A,TMMatrix.record_eq (placeGate (widenLayout h) g) A,pvHeading]
      rfl

theorem splitRows {A B : Circuit n} {rows : List Tape}
    (hr : List.Forall₂ (Describes p) (A ++ B) rows) :
    ∃ a b, rows = a ++ b ∧ List.Forall₂ (Describes p) A a ∧ List.Forall₂ (Describes p) B b := by
  induction A generalizing rows with
  | nil => exact ⟨[],rows,rfl,.nil,hr⟩
  | cons g A ih =>
    cases hr with
    | cons he hu =>
      obtain ⟨a,b,rfl,ha,hb⟩ := ih hu
      exact ⟨_::a,b,rfl,.cons he ha,hb⟩

theorem untie {A : Circuit n} {B : Circuit m} {rows : List Tape}
    (hr : List.Forall₂ (Describes p) (pvTie A B) rows) :
    ∃ a b, rows = a ++ b ∧ List.Forall₂ (Describes p) A a ∧ List.Forall₂ (Describes p) B b := by
  obtain ⟨a,b,he,ha,hb⟩ := splitRows (A:=widen (Nat.le_add_right n m) A)
    (B:=widen (Nat.le_add_left m n) B) hr
  exact ⟨a,b,he,narrow _ ha,narrow _ hb⟩

theorem transfer {C D : ∀ i, Circuit (f i)} (hc : Uniform parameters f C)
    (hl : ∀ i, (C i).length = (D i).length)
    (hr : ∀ i p rows, List.Forall₂ (Describes p) (C i) rows →
      List.Forall₂ (Describes p) (D i) rows) : Uniform parameters f D := by
  obtain ⟨y,hy,hs⟩ := (uniform_iff parameters C).mp hc
  refine (uniform_iff parameters D).mpr ⟨y,?_,?_⟩
  · refine hy.reindex id Polynomial.X ?_
    intro t
    simp only [Polynomial.eval_X,id,charge,hl,le_refl]
  · intro t
    obtain ⟨rows,h,e⟩ := hs t
    exact ⟨rows,hr t.1 t.2 rows h,e⟩

end PositiveConnect

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coin Error
section

/-! # Uniform forward and adjoint projection errors -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open RoutingRecord (Word)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

open UniformDigitCoin (join_eq)
variable {x u : BitVec w} {t : Word p} {f c : Bool} {v : ℕ → Bool}

def pcTarget (N : ℕ) (x : BitVec w) :=
  ∑ f : Bool, (pcAmp x f:ℂ) • basisPad N (pcLabel x f)

theorem pcNorm (x : BitVec w) :
    (∑ f : Bool, (pcAmp x f:ℂ) * pcAmp x f) = 1 := by
  simp only [Fintype.sum_bool,← sq,← Complex.ofReal_pow,pcAmp_sq,← Complex.ofReal_add]
  simp [pcProb]

theorem pcInput_norm (b : Bits n) : ‖basisPad N b‖ = 1 := by simp [basisPad,ket]

theorem pcTarget_norm (h : w+1≤N) (x : BitVec w) : ‖pcTarget N x‖ = 1 := by
  have hh : ⟪pcTarget N x,pcTarget N x⟫_ℂ = 1 := by
    rw [pcTarget]
    simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,basisPad_delta h,
      pcLabel_eq,true_and,Complex.conj_ofReal]
    simpa using pcNorm x
  rw [inner_self_eq_norm_sq_to_K] at hh
  change (↑‖pcTarget N x‖:ℂ)^2 = 1 at hh
  rw [← Complex.ofReal_pow] at hh
  have hh' : ‖pcTarget N x‖^2 = 1 := by
    simpa only [Complex.ofReal_re,Complex.one_re] using congrArg Complex.re hh
  nlinarith [norm_nonneg (pcTarget N x)]

theorem pcAngle : (Real.sin (GridAmplification.angle 1):ℂ) = ((1/2:ℝ):ℂ) := by
  rw [show GridAmplification.angle 1 = Real.pi / 6 by unfold GridAmplification.angle; norm_num,
    Real.sin_pi_div_six]

theorem pcRate_vector (x : BitVec w) (f : Bool) (p : ℕ) (b : Bits n) :
    ‖(pcRate x f p:ℂ) • basisPad N b - ((1/2:ℝ):ℂ) • ((pcAmp x f:ℂ) • basisPad N b)‖ ≤
      ((2:ℝ)^p)⁻¹ := by
  rw [smul_smul,← sub_smul,norm_smul,pcInput_norm,mul_one,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact pcRate_error x f p

theorem pcForward_error (x : BitVec w) (p : ℕ) :
    ‖tagProject (w+1) (pcRoom w p) (run (pcWave w p) (basisPad (pcRoom w p) (code x))) -
      (Real.sin (GridAmplification.angle 1):ℂ) • pcTarget (pcRoom w p) x‖ ≤ 2*((2:ℝ)^p)⁻¹ := by
  rw [pcForward,pcTarget,pcAngle,Finset.smul_sum,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [Fintype.sum_bool,two_mul]
  exact add_le_add (pcRate_vector _ _ _ _) (pcRate_vector _ _ _ _)

theorem pcReverse_error (x : BitVec w) (p : ℕ) :
    let N := pcRoom w p
    ‖tagProject w N ((run (pcWave w p)).symm (pcTarget N x)) -
      (Real.sin (GridAmplification.angle 1):ℂ) • basisPad N (code x)‖ ≤ 2*((2:ℝ)^p)⁻¹ := by
  let z := basisPad (pcRoom w p) (code x)
  let r : ℂ := ((1/2:ℝ):ℂ)
  have hs : r • z = ∑ f : Bool, (pcAmp x f:ℂ) • (r • ((pcAmp x f:ℂ) • z)) := by
    calc
      r • z = (∑ f : Bool, (pcAmp x f:ℂ) * pcAmp x f) • (r • z) := by rw [pcNorm,one_smul]
      _ = _ := by
        rw [Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro f _
        module
  dsimp only
  rw [pcAngle,hs]
  simp only [pcTarget,map_smul,map_sum,pcReverse,← Finset.sum_sub_distrib,← smul_sub]
  have hb (f : Bool) : ‖(pcAmp x f:ℂ) •
      ((pcRate x f p:ℂ) • z - r • ((pcAmp x f:ℂ) • z))‖ ≤ ((2:ℝ)^p)⁻¹ := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ pcAmp x f from Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pcAmp_le x f)).trans
      (pcRate_vector x f p (code x))
  apply (norm_sum_le _ _).trans
  rw [Fintype.sum_bool,two_mul]
  exact add_le_add (hb true) (hb false)

end FourierSchur.SmallUniform

end
end

-- Main Dag Program Fee
section

/-! The exact row count is affine in the exponent length. Its coefficients are polynomial in the precision and radial depth. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6700
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.SmallUniform
open Model EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt)
open BitCircuit (code width)
open NandCompiler (join)
open ElementaryFixed (W C quant mul cmul ofNatWord)
open ElementarySize (IsPolynomial const index)
open LinearOccupationOracle (precision depth evaluator)
open LinearOccupationDAG (Aux Input)
open scoped Classical
namespace MainDag
variable {n m p k l i b κ : ℕ} {N M P K L B J : ℕ → ℕ}

def fee (p l b : ℕ) :=
  let t := (timesC p).count
  let g := scaledFee p + gaussFee p l
  let base := (scaledFee p+4+t)+g+t
  (0+g+t)+(base+powerFee p b)+t

theorem program_count (n b p l : ℕ) : (program n b p l).count = fee p l b := rfl

theorem fee_mono (p l : ℕ) {a b : ℕ} (h : a ≤ b) : fee p l a ≤ fee p l b := by
  have he : powerFee p a ≤ powerFee p b := Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left he _) _) _

theorem fee_cost (hp : IsPolynomial P) (hl : IsPolynomial L) (hb : IsPolynomial B) :
    IsPolynomial (fun q => fee (P q) (L q) (B q)) := by
  have ht := substitute timesC_cost hp
  have hs := substitute scaled_cost hp
  have hg := hs.add (gauss_cost hp hl)
  have ha := ((((hs.add (const 4)).add ht).add hg).add ht)
  exact ((((const 0).add hg).add ht).add (ha.add (power_cost hp hb))).add ht

theorem fee_fast (hp : Small P) (hl : Small L) (hb : Fast B) :
    Fast (fun q => fee (P q) (L q) (B q)) := by
  have ht := (program_print (Small.const 0) hb hp hl).printed.count
  simp only [program_count] at ht
  exact ht

theorem precision_small (hk : Small K) : Small (fun q => precision (K q)) :=
  (Small.const 1024).mul (hk.add (Small.const 1))
theorem depth_small (hk : Small K) : Small (fun q => depth (K q)) :=
  (Small.const 64).mul (hk.add (Small.const 1))
theorem precision_cost : IsPolynomial precision := (const 1024).mul (index.add (const 1))
theorem depth_cost : IsPolynomial depth := (const 64).mul (index.add (const 1))

end MainDag

end FourierSchur.SmallUniform

end
end

-- Main Horner Charge
section

/-! # Exact program charges for a three-shear pass -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM MainShear
open SmallUniform hiding work
open NandCompiler (ket join)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open ShearGatesWords ShearGatesHorner ShearGatesTaylor ShearGatesNumbers
open scoped Classical
variable {n w p q b d κ m k t : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}
open ShearGatesCost (Reg execute push pull)
open ShearGatesPhysical (relative)
open ShearGatesBudget (work parameter)

variable {F : Family τ} {hn : 0<n} {hp : 0<p} {hw : 0<w} {hq : 0<q} {hb : b+1+q≤w}

def cap (F : Family τ) (hn : 0<n) (hw : 0<w) :=
  30*(w+1)^2*n*n + (F.low hn hw).count

theorem cap_base (hc : k ≤ 30*(w+1)^2) : k*n*n ≤ cap F hn hw :=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)).trans (Nat.le_add_right ..)

theorem cap_three : 3 ≤ cap F hn hw :=
  calc
    3 ≤ 3*n*n := by
      rw [Nat.mul_assoc]
      simpa using Nat.mul_le_mul_left 3 (Nat.mul_pos hn hn)
    _ ≤ _ := cap_base (by nlinarith)

theorem cap_span (hq : q≤w) : span n q ≤ cap F hn hw := by
  rw [show span n q = q*n*n by unfold span; ring]
  exact cap_base (by nlinarith)

theorem cap_atom (op : WordOp) (hq : 0<q) (h : q≤w) :
    (arith op hn hq).count ≤ cap F hn hw := by
  change (atom op hq).count*n*n ≤ _
  exact cap_base (by nlinarith [atom_bound op hq])

theorem cap_fill (m : ℕ) (a : Fin n → Fin n → ℕ) :
    (fill hn hw m a).count ≤ cap F hn hw := by
  change 2*n*n ≤ _
  exact cap_base (by nlinarith)

theorem cap_trim (hq : 0<q) (hb : b+1+q≤w) :
    (trim hn hw hq hb).count ≤ cap F hn hw := by
  change (2+(atom .plus hw).count)*n*n ≤ _
  exact cap_base (by nlinarith [atom_bound .plus hw])

theorem charge_c (A : BinaryMap p q) (B : BinaryMap q m) :
    (B.comp A).count = A.count+B.count := rfl
theorem charge_p (A : BinaryMap p q) (B : BinaryMap p m) :
    (A.pair B).count = A.count+B.count := rfl
theorem charge_d (A : BinaryMap p m) (B : BinaryMap q k) :
    (duo hp hq A B).count = 0+A.count+(0+B.count) := rfl
theorem charge_i (hp : 0<p) : (positiveId hp).count = 0 := rfl
theorem charge_l (hp : 0<p) (q : ℕ) : (BinaryMap.fst hp q).count = 0 := rfl
theorem charge_r (p : ℕ) (hq : 0<q) : (BinaryMap.snd p hq).count = 0 := rfl
theorem charge_e (hn : 0<n) (hp : 0<p) (hw : 0<w) :
    (extend hn hp hw).count = 0 := by change 0*n*n=0; simp
theorem charge_t (hn : 0<n) (hw : 0<w) :
    (transpose hn hw).count = 0 := by change 0*n*n=0; simp

theorem cap_mul : (mult F hn hw).count ≤ 6*cap F hn hw := by
  have hl : (F.low hn hw).count ≤ cap F hn hw := Nat.le_add_left ..
  have ha := cap_atom (F:=F) (hn:=hn) (hw:=hw) .plus hw le_rfl
  have hb := cap_atom (F:=F) (hn:=hn) (hw:=hw) .diff hw le_rfl
  simp only [mult,charge_p,charge_c,charge_d,charge_l,charge_r,zero_add]
  omega

theorem cap_vec (op : WordOp) (hq : 0<q) (h : q≤w) :
    (vector op hn hq).count ≤ 2*cap F hn hw := by
  have ha := cap_atom (F:=F) (hn:=hn) (hw:=hw) op hq h
  simp only [vector,combo,charge_p,charge_c,charge_d,charge_l,charge_r,zero_add]
  omega

theorem cap_minus : (minus hn hw).count ≤ 2*cap F hn hw := by
  have ha := cap_atom (F:=F) (hn:=hn) (hw:=hw) .diff hw le_rfl
  have ht := cap_fill (F:=F) (hn:=hn) (hw:=hw) (span n w) (fun _ _ => 0)
  simp only [minus,charge_p,charge_c,charge_i]
  omega

theorem cap_turn (t : Bool) : (turnMap hn hw t).count ≤ 2*cap F hn hw := by
  have ha := cap_minus (F:=F) (hn:=hn) (hw:=hw)
  cases t <;> simp only [turnMap,if_true,Bool.false_eq_true,if_false,charge_d,charge_i,charge_t] <;> omega

theorem cap_center (hq : 0<q) : (center hn hq hw).count ≤ 6*cap F hn hw := by
  have ha := cap_vec (F:=F) (hn:=hn) (hw:=hw) .plus hw le_rfl
  have ht := cap_fill (F:=F) (hn:=hn) (hw:=hw) (size n q) (fun _ _ => 1)
  simp only [center,charge_p,charge_c,charge_d,charge_e]
  omega

theorem cap_shift (hq : 0<q) (hb : b+1+q≤w) (t : Bool) :
    (shift F hn hw hq hb t).count ≤ 16*cap F hn hw := by
  have ha := cap_turn (F:=F) (hn:=hn) (hw:=hw) t
  have ht := cap_center (F:=F) (hn:=hn) (hw:=hw) hq
  have he := cap_trim (F:=F) (hn:=hn) (hw:=hw) hq hb
  have hm := cap_mul (F:=F) (hn:=hn) (hw:=hw)
  simp only [shift,charge_d,charge_c]
  omega

end FourierSchur.MainHorner

end
end

-- Main Shear End Apply
section

/-! # Placement of the actual Horner gate list on the packed registers -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainShearEnd

open Model Control GridFlagAux CountLayout ShearEndLayout
open NandCompiler (ket join zeros quantum quantum_ket clean_ket expand)
open SmallUniform (basisPad basisPad_trailing)
open ShearGatesWords (Block)
open ShearGatesNumbers
open ShearGatesHorner (control)
open ShearGatesBudget (work)
open MainShear (Family)
open MainHorner (room program reg_fit program_run)
open scoped Classical ShearGatesPhysical

variable {n p κ t a r w s m : ℕ} {τ : ℝ}

def pads (L : Layout m w (s+a)) (e : w+a = r) : Layout m r s :=
  adjust (promote L (turn (flat s a))) (finCongr e.symm)

theorem pads_embed (L : Layout m w (s+a)) (e : w+a = r) (x : Bits w) :
    embed L (ket x) = embed (pads L e) (basisPad r x) := by
  subst r
  rw [← basisPad_trailing x a]
  have he : basisPad (w+a) (join x (zeros a)) = ket (join x (zeros a)) := by
    apply congrArg ket
    funext j
    rw [Reach.zeroFill,dif_pos j.isLt]
  rw [he,← clean_ket,pads,adjust_embed]
  have hr (v : Space (w+a)) : rearrange (finCongr (rfl : w+a=w+a)) v = v := rfl
  rw [hr]
  apply (split (promote L (turn (flat s a)))).injective
  apply PiLp.ext
  intro i
  rw [promote_block,CountLayout.block]

def programLayout (n p κ t a : ℕ) (e : regSize n p (2*κ)+a=r) :
    Layout (widthAll n p κ t+a) r (t+B (modes n)) :=
  pads (activeLayout n p κ t a) e

theorem placed {F : Block n p → Mat n} (t : ℕ) (e : regSize n p (2*κ)+a=r)
    (C : Circuit r) (hc : ∀ x : ShearGatesCost.Reg n p (2*κ),
      run C (basisPad r (reg x)) =
        basisPad r (reg (ShearGatesPhysical.relative F (2*κ) x))) :
    Applied (κ:=κ) (a:=a) (t:=t) F (place (programLayout n p κ t a e) C) := by
  intro v
  rw [← expand v,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,map_smul,map_smul]
  apply congrArg (v i • ·)
  obtain ⟨x,rfl⟩ := (regs n p (2*κ)).surjective i
  rw [regs_apply,quantum_ket,bitPerm_code,programLayout,
    pads_embed _ e (reg x), pads_embed _ e (reg (ShearGatesPhysical.relative F (2*κ) x)),
    active,hc]

def extra (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :=
  room F hn hp hk d - regSize n p (2*κ)

theorem total (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    regSize n p (2*κ) + extra F hn hp hk d = room F hn hp hk d :=
  Nat.add_sub_of_le (reg_fit F hn hp hk d)

def gate (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d t : ℕ) :
    Circuit (widthAll n p κ t+extra F hn hp hk d) :=
  place (programLayout n p κ t _ (total F hn hp hk d)) (program F hn hp hk d)

theorem gate_length (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d t : ℕ) :
    (gate F hn hp hk d t).length = (program F hn hp hk d).length := place_length _ _

theorem gate_applied (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d t : ℕ) :
    Applied (κ:=κ) (a:=extra F hn hp hk d) (t:=t) (control κ d (work p κ d)) (gate F hn hp hk d t) :=
  placed t (total F hn hp hk d) _ (program_run F hn hp hk d)

end FourierSchur.MainShearEnd

end
end

-- Main Shear Route
section

/-! # Reversible layout change on the full reference and control superposition -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.MainShear
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open SchurCode (pack)
open Rank (ZMat)
open scoped Classical
variable {v R d n w p m k t i j L A Z N M a κ b s r : ℕ} {τ : ℝ}
variable {f g h l e u z : ℕ → ℕ}
open OriginalAlphabet.WalkPrinter (power_fast)
variable {I : Type} {F : ℕ → ℕ} {V : ℕ → Bool}
open MainShearEnd (modes widthAll)
open LinearOccupationParallel (Labels)
open LinearOccupationSort (bits)
open BitCircuit (width)
open ShearGatesWords (Block)
open ShearEndAction (cutoff)
open TensorPad (T)
open TensorCall (Header header)
open scoped ShearGatesPhysical
variable {A' B' C' D' E' : ℕ → ℕ}
open DigitalPulse.Edge.Binary (result matrix)
open ShearEndJoint (State operator)
open SchurControl (carry)
open TensorShear (embed)
open SchurFront (VariableInput)
open TensorCall (controlled state Sample)
variable [NeZero L]

abbrev extra (a κ t : ℕ) := MainShearEnd.N (modes a) κ+t
abbrev visible (L a p : ℕ) := shell a p (width (Header L))
abbrev innerSpan (L a p κ t b : ℕ) := width (Header L)+(widthAll a p κ t+b)

def exposed (v : State (T L a) a p L) : Space (visible L a p) :=
  ∑ h, ∑ r : T L a, ∑ u : ↥(cutoff a L),
    v r h u • ket (exterior h (code (header r.val)) u)

theorem exposed_eq (ha : 2≤a) (μ : Block a p → ℂ) (x : Block a p → VariableInput L a) :
    exposed (state ha μ x) = controlled matrix (MainTensor.counts ha ∘ x) μ := by
  simp only [exposed,TensorCall.state_apply,PiLp.smul_apply,smul_eq_mul,controlled,
    Function.comp_apply,MainTensor.counts,map_sum,map_smul,Finset.smul_sum,smul_smul,
    ShuffleLift.slot_ket,GridFlagAux.pack_turn]
  rfl

theorem embedded_eq (κ t b : ℕ) (v : State (T L a) a p L) :
    embed (MainShearEnd.encode κ t b v) =
      ∑ h : Block a p, ∑ r : T L a, ∑ u : ↥(cutoff a L),
        v r h u • ket (interior h (code (header r.val)) u (extra a κ t) b) := by
  rw [embed]
  conv_rhs => rw [Finset.sum_comm]
  simp only [MainShearEnd.encode_eq_sum,map_sum,map_smul,TensorCall.store_ket,interior]

abbrev layoutSpan (L a p κ t b : ℕ) := visible L a p + innerSpan L a p κ t b + 2 + 2 + 3

theorem leftFit (L a p κ t b : ℕ) : visible L a p ≤ layoutSpan L a p κ t b := by
  unfold layoutSpan;omega

theorem rightFit (L a p κ t b : ℕ) : innerSpan L a p κ t b ≤ layoutSpan L a p κ t b := by
  unfold layoutSpan;omega

def layout (ha : 2≤a) (L p κ t b : ℕ) : Circuit (layoutSpan L a p κ t b) :=
  codec (incoming ha p (width (Header L)) (extra a κ t) b)
    (outgoing ha p (width (Header L)) (extra a κ t) b)

theorem layout_run (ha : 2≤a) (hL : L≤a^2) (κ t b : ℕ) (v : State (T L a) a p L) :
    run (layout ha L p κ t b) (ReachPad (leftFit L a p κ t b) (exposed v)) =
      ReachPad (rightFit L a p κ t b) (embed (MainShearEnd.encode κ t b v)) := by
  simp only [embedded_eq,exposed,map_sum,map_smul]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun u _ => congrArg (fun z => v r h u • z) ?_
  exact codec_run (incoming_run ha hL h (code (header r.val)) u (extra a κ t) b)
    (outgoing_run ha hL h (code (header r.val)) u (extra a κ t) b)

theorem layout_inverse (ha : 2≤a) (hL : L≤a^2) (κ t b : ℕ) (v : State (T L a) a p L) :
    run (dagger (layout ha L p κ t b))
      (ReachPad (rightFit L a p κ t b) (embed (MainShearEnd.encode κ t b v))) =
      ReachPad (leftFit L a p κ t b) (exposed v) := undo_action (layout_run ha hL κ t b v)

theorem layout_fee (ha : 2≤a) (L p κ t b : ℕ) :
    (layout ha L p κ t b).length ≤ 12*(2+2) + visible L a p + 2*innerSpan L a p κ t b :=
  codec_fee (incoming ha p (width (Header L)) (extra a κ t) b)
    (outgoing ha p (width (Header L)) (extra a κ t) b)

end FourierSchur.MainShear

end
end

-- Main Shear Ports TM
section

/-! # One binary generator for both changes of layout -/
set_option autoImplicit false
set_option maxHeartbeats 84000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.MainShear
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open SchurCode (pack)
open Rank (ZMat)
open scoped Classical
variable {v R d n w p m k t i j L A Z N M a κ b s r : ℕ} {τ : ℝ}
variable {f g h l e u z : ℕ → ℕ}
open OriginalAlphabet.WalkPrinter (power_fast)
variable {I : Type} {F : ℕ → ℕ} {V : ℕ → Bool}
open MainShearEnd (modes widthAll)
open LinearOccupationParallel (Labels)
open LinearOccupationSort (bits)
open BitCircuit (width)
open ShearGatesWords (Block)
open ShearEndAction (cutoff)
open TensorPad (T)
open TensorCall (Header header)
open scoped ShearGatesPhysical
variable {A' B' C' D' E' : ℕ → ℕ}
open DigitalPulse.Edge.Binary (result matrix)
open ShearEndJoint (State operator)

theorem modes_fast (hf : Fast f) : Fast (fun q => modes (f q)) :=
  nprod (fast_const 2) (npow hf 2)

theorem field_fast (hf : Fast f) : Fast (fun q => bits (f q)) :=
  log2_small.binary.comp (nprod (fast_const 2) hf)

theorem labelSpan_fast (hf : Fast f) : Fast (fun q => labelSpan (f q)) :=
  nprod (nprod hf hf) (field_fast (nprod hf hf))

theorem fullSpan_fast (hf : Fast f) : Fast (fun q => fullSpan (f q)) :=
  nprod (modes_fast hf) (field_fast (modes_fast hf))

theorem control_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => MainShearEnd.controlWidth (f q) (g q)) :=
  MainHorner.zf hf hg

theorem header_fast (hf : Fast f) : Fast (fun q => width (Header (f q))) := by
  have hi := log2_small.binary.comp hf
  have ht := nprod hf (nplus hi hi)
  exact nplus (log2_small.binary.comp (nplus hf (fast_const 1))) (nplus ht ht)

theorem result_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => result (f q) (g q)) := nprod (nprod (fast_const 2) (nprod hf hf)) hg

theorem shell_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => shell (f q) (g q) (e q)) :=
  nplus (result_fast hf hg) (nplus he (labelSpan_fast hf))

theorem core_fast (hf : Fast f) (hg : Fast g) (he : Fast e) (hz : Fast z) (hu : Fast u) :
    Fast (fun q => core (f q) (g q) (e q) (z q) (u q)) :=
  nplus he (nplus (nplus (nplus hz (fullSpan_fast hf)) (control_fast hf hg)) hu)

def paddedLayer (a p A Z : ℕ) :=
  joinAt Z (fun _ => shell a p A)
    (stretch (result a p+A) (shell a p A) (a*a) (bits (a*a)) (bits (modes a)))

def registerLayer (a p A Z : ℕ) :=
  joinAt (Z+fullSpan a) (paddedLayer a p A Z) id

def scratchLayer (a p A Z : ℕ) :=
  joinAt (Z+fullSpan a+MainShearEnd.controlWidth a p) (registerLayer a p A Z)
    (fun _ => shell a p A)

def plugs (a p A Z : ℕ) :=
  joinAt A (offset (result a p)) (scratchLayer a p A Z)

theorem plugs_out (ha : 2≤a) (p A Z b : ℕ) :
    (incoming ha p A Z b).out = plugs a p A Z := rfl

theorem constBits_fast (hf : Fast f) : TableBits (fun q _ => f q) := fun {_} _ => hf

set_option diagnostics true in
theorem pad_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hz : Fast z) :
    TableBits (fun q => paddedLayer (f q) (g q) (e q) (z q)) := by
  have hv := shell_fast hf hg he
  have hy := result_fast hf hg
  intro i hi
  exact joinAt_fast (A:=fun q _ => shell (f q) (g q) (e q)) hz (constBits_fast hv) (stretch_fast (nplus hy he) hv (nprod hf hf)
    (field_fast (nprod hf hf)) (field_fast (modes_fast hf))) hi

theorem register_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hz : Fast z) :
    TableBits (fun q => registerLayer (f q) (g q) (e q) (z q)) := by
  have hh : TableBits (fun _ : ℕ => id) := fun {_} hi => hi
  intro i hi
  exact joinAt_fast (nplus hz (fullSpan_fast hf)) (pad_print hf hg he hz) hh hi

theorem scratch_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hz : Fast z) :
    TableBits (fun q => scratchLayer (f q) (g q) (e q) (z q)) := by
  intro i hi
  exact joinAt_fast (B:=fun q _ => shell (f q) (g q) (e q)) (nplus (nplus hz (fullSpan_fast hf)) (control_fast hf hg))
    (register_print hf hg he hz) (constBits_fast (shell_fast hf hg he)) hi

theorem plugs_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hz : Fast z) :
    TableBits (fun q => plugs (f q) (g q) (e q) (z q)) := by
  intro i hi
  exact joinAt_fast he (offset_fast (result_fast hf hg)) (scratch_print hf hg he hz) hi

theorem incoming_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hz : Fast z)
    (ha : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => incoming (ha q) (g q) (e q) (z q) (u q)) := by
  refine ⟨fast_const 2,firstPair_fast,?_⟩
  simp only [plugs_out]
  exact plugs_print (hf.comp TMPair.unpair.fst) (hg.comp TMPair.unpair.fst)
    (he.comp TMPair.unpair.fst) (hz.comp TMPair.unpair.fst)

theorem outgoing_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hz : Fast z) (hu : Fast u)
    (ha : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => outgoing (ha q) (g q) (e q) (z q) (u q)) := by
  have ht := TMPair.unpair.fst
  have hm := hf.comp ht
  have hi := he.comp ht
  have hx := hz.comp ht
  have hv := (core_fast hf hg he hz hu).comp ht
  have hy := (result_fast hf hg).comp ht
  have hb := nplus hx (fullSpan_fast hm)
  have hd : TableBits _ := stretch_fast (nplus hi hx) hv (modes_fast hm)
    (field_fast (modes_fast hm)) (field_fast (nprod hm hm))
  have hh : TableBits (fun _ : ℕ => id) := fun {_} hi => hi
  exact ⟨fast_const 2,firstPair_fast,
    joinAt_fast hy (offset_fast (nplus hi hb)) (joinAt_fast hi hh hd)⟩

end FourierSchur.MainShear

end
end

-- Main Horner Length
section

/-! # Integer budget from one arithmetic pass to the reversible circuit -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM MainShear
open SmallUniform hiding work
open NandCompiler (ket join)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open ShearGatesWords ShearGatesHorner ShearGatesTaylor ShearGatesNumbers
open scoped Classical
variable {n w p q b d κ m k t : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}
open ShearGatesCost (Reg execute push pull)
open ShearGatesPhysical (relative)
open ShearGatesBudget (work parameter)

variable {F : Family τ} {hn : 0<n} {hp : 0<p} {hw : 0<w} {hq : 0<q} {hb : b+1+q≤w}

theorem cap_diag (m : ℕ) (a : ℤ) : (diagonal hn hw m a).count ≤ 2*cap F hn hw := by
  rw [diagonal,charge_p,two_mul]
  exact Nat.add_le_add (cap_fill ..) (cap_fill ..)

theorem cap_step (hp : 0<p) (κ d i : ℕ) :
    (step F hn hp hw κ d i).count ≤ 12*cap F hn hw := by
  have h₁ := cap_diag (F:=F) (hn:=hn) (hw:=hw) (size n p+size n w) (coef κ d i)
  have h₂ := cap_vec (F:=F) (hn:=hn) (hw:=hw) .plus hw le_rfl
  have h₃ := cap_mul (F:=F) (hn:=hn) (hw:=hw)
  have h₄ := cap_minus (F:=F) (hn:=hn) (hw:=hw)
  simp only [step,imaginary,charge_p,charge_c,charge_l,charge_r,charge_e]
  omega

theorem cap_process (hp : 0<p) (κ d : ℕ) :
    (process F hn hp hw κ d).count ≤ (2+20*depth κ)*cap F hn hw := by
  let B := cap F hn hw
  have ht : size n w ≤ 2*B := by
    rw [size,two_mul]
    exact Nat.add_le_add (cap_span le_rfl) (cap_span le_rfl)
  have hs : (step F hn hp hw κ d 0).count ≤ 12*B := cap_step ..
  change (diagonal hn hw (size n p) 0).count + ((step F hn hp hw κ d 0).count + 4*size n w)*depth κ ≤ _
  rw [add_mul 2,show 20*depth κ*cap F hn hw = 20*B*depth κ by unfold B; ring]
  exact Nat.add_le_add (cap_diag ..) (Nat.mul_le_mul_right _ (by omega))

theorem cap_push (hq : 0<q) (hb : b+1+q≤w) (t : Bool) :
    (pushMap F hn hw hq hb t).count ≤ 18*cap F hn hw := by
  have h₁ := cap_vec (F:=F) (hn:=hn) (hw:=hw) .diff hq (by omega)
  have h₂ := cap_shift (F:=F) (hn:=hn) (hw:=hw) hq hb t
  simp only [pushMap,charge_p,charge_c,charge_l,charge_r]
  omega

theorem cap_forward (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    (forward F hn hp hk d).count ≤ (56+20*depth κ)*cap F hn (work_pos p κ d) := by
  have h₁ := cap_push (F:=F) (hn:=hn) (hw:=work_pos p κ d) (two_pos hk) (work_fit p κ d)
  have ha := h₁ false
  have hb := h₁ true
  have h₂ := cap_process (F:=F) (hn:=hn) (hw:=work_pos p κ d) hp κ d
  rw [add_mul] at h₂ ⊢
  simp only [forward,pushTriple,charge_p,charge_c,charge_l,charge_r]
  omega

theorem cap_pull (hq : 0<q) (hb : b+1+q≤w) (t : Bool) :
    (pullMap F hn hw hq hb t).count ≤ 18*cap F hn hw := by
  have h₁ := cap_vec (F:=F) (hn:=hn) (hw:=hw) .plus hq (by omega)
  have h₂ := cap_shift (F:=F) (hn:=hn) (hw:=hw) hq hb t
  simp only [pullMap,charge_p,charge_c,charge_l,charge_r]
  omega

theorem cap_backward (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    (backward F hn hp hk d).count ≤ (56+20*depth κ)*cap F hn (work_pos p κ d) := by
  have h₁ := cap_pull (F:=F) (hn:=hn) (hw:=work_pos p κ d) (two_pos hk) (work_fit p κ d)
  have ha := h₁ false
  have hb := h₁ true
  have h₂ := cap_process (F:=F) (hn:=hn) (hw:=work_pos p κ d) hp κ d
  rw [add_mul] at h₂ ⊢
  simp only [backward,pullTriple,charge_p,charge_c,charge_l,charge_r]
  omega

theorem cap_program (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    room F hn hp hk d + (program F hn hp hk d).length ≤
      (1600+520*depth κ)*cap F hn (work_pos p κ d) := by
  let B := cap F hn (work_pos p κ d)
  have h₁ : span n p ≤ B := cap_span (by unfold work; omega)
  have h₂ : span n (2*κ) ≤ B := cap_span (by unfold work; omega)
  have h₃ : 3 ≤ B := cap_three
  have hr : regWidth n p (2*κ) ≤ 6*B := by unfold regWidth planeWidth size; omega

  have hf := cap_forward F hn hp hk d
  have hb := cap_backward F hn hp hk d
  have hc := codec_fee (forward F hn hp hk d) (backward F hn hp hk d)
  apply (Nat.add_le_add_left hc _).trans
  unfold room bridgeRoom
  rw [add_mul,mul_assoc] at hf hb ⊢
  omega

end FourierSchur.MainHorner

end
end
