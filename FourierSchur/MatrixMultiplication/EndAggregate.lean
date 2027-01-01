import FourierSchur.Uniformity.PositiveOracleStable
import FourierSchur.Uniformity.PositiveScanSite
import FourierSchur.CircuitAssembly.Dyadic
import FourierSchur.Uniformity.CosetMiddleCircuit
import FourierSchur.Uniformity.PositiveFixedValidity

-- Main Shear End Aggregate
section

/-! # Sampled cell amplitudes on the packed count and control registers -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainShearEnd
open scoped ShearGatesPhysical

open Model Control GridFlagAux MeasureTheory Finset
open ShearGatesWords (Block)
open ShearGatesNumbers
open ShearGatesReference (Levels)
open ShearGatesPhysical (Plane Label identify)
open ShearEndLayout FiniteShears
open ExactThree (zeroBits ket)
open MainHorner (block)

variable {n p q κ t : ℕ}

abbrev N (m κ : ℕ) := m * MainCount.planeWidth κ
abbrev B (m : ℕ) := m * LinearOccupationSort.bits m

abbrev SumWidth (n κ t : ℕ) := N (modes n) κ + t + B (modes n)

def start (κ t : ℕ) (s : Finset (Levels n)) (x : Levels n → ℂ) : Space (SumWidth n κ t) :=
  ∑ u ∈ s, x u • branch (MainCount.label (label u)) (ket (zeroBits (N (modes n) κ + t)))

def sampled (κ : ℕ) (s : Finset (Levels n)) (x : Levels n → ℂ) : Space (N (modes n) κ) :=
  ∑ u ∈ s, x u • out κ u

def stored (κ t : ℕ) (s : Finset (Levels n)) (x : Levels n → ℂ) : Space (SumWidth n κ t) :=
  branch (zeroBits (B (modes n))) (clean (N (modes n) κ) t (sampled κ s x))

theorem cell (s : Finset (Levels n)) (x : Levels n → ℂ) (j : Label n q) :
    ShearCells.amplitude j (input s x) = ∑ u ∈ s,
      x u * ShearCells.amplitude j (fun p => Shears.array u (ShearTranslation.join p)) := by
  have hm (u : Levels n) : IntegrableOn (fun p => x u * Shears.array u (ShearTranslation.join p))
      (ShearCells.tile j) := by
    exact (CellPermutation.local_integrable (ShearCells.tile_finite j)
      ((Shears.array_memLp u).comp_measurePreserving ShearTranslation.join_volume)).const_mul (x u)
  unfold ShearCells.amplitude CellPermutation.sample input ShearGradient.wave
  rw [integral_finsetSum _ (fun u _ => hm u), Finset.mul_sum]
  exact sum_congr rfl fun u _ => by rw [integral_const_mul]; ring

theorem sample_at (hn : 1 ≤ n) (s : Finset (Levels n))
    (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2) (x : Levels n → ℂ) (z : Plane n (2*κ)) :
    sampled κ s x (present z) = ShearCells.amplitude (identify n (2*κ) z) (input s x) := by
  rw [sampled, WithLp.ofLp_sum, Finset.sum_apply, cell]
  exact sum_congr rfl fun u hu => by rw [PiLp.smul_apply,smul_eq_mul,output_at hn u (hs u hu)]

def atCell (q : ℕ) (s : Finset (Levels n)) (μ : Block n p → ℂ)
    (x : Block n p → Levels n → ℂ) : Space (regSize n p q) :=
  vector (q:=q) (fun h j => μ h * ShearCells.amplitude j (input s (x h)))

theorem index_identify (h : Block n p) (z : Plane n q) :
    index n p q (h, identify n q z) = reg (h,z) := by
  change reg (h,(identify n q).symm (identify n q z)) = _
  rw [Equiv.symm_apply_apply]

theorem match_cells (hn : 1 ≤ n) (s : Finset (Levels n))
    (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2) (μ : Block n p → ℂ) (x : Block n p → Levels n → ℂ)
    (h : Block n p) :
    split (flat (N (modes n) κ) (controlWidth n p))
      (rearrange (arrange n p (2*κ)) (atCell (2*κ) s μ x)) (block h) =
      μ h • sampled κ s (x h) := by
  apply PiLp.ext
  intro i
  obtain ⟨z,rfl⟩ := present_onto n (2*κ) i
  rw [split_pack, rearrange_apply, aligned, ← index_identify, atCell, at_index,
    PiLp.smul_apply, smul_eq_mul, sample_at hn s hs]

abbrev widthAll (n p κ t : ℕ) := SumWidth n κ t + controlWidth n p

def register (κ t : ℕ) (s : Finset (Levels n)) (μ : Block n p → ℂ)
    (x : Block n p → Levels n → ℂ) : Space (widthAll n p κ t) :=
  (split (flat _ _)).symm (WithLp.toLp 2 (fun i =>
    μ ((controls n p).symm i) • start κ t s (x ((controls n p).symm i))))

theorem read_register (s : Finset (Levels n)) (μ : Block n p → ℂ)
    (x : Block n p → Levels n → ℂ) (h : Block n p) :
    split (flat (SumWidth n κ t) (controlWidth n p)) (register κ t s μ x) (block h) =
      μ h • start κ t s (x h) := by
  rw [register, LinearIsometryEquiv.apply_symm_apply]
  change μ ((controls n p).symm (controls n p h)) •
    start κ t s (x ((controls n p).symm (controls n p h))) = _
  rw [Equiv.symm_apply_apply]

end FourierSchur.MainShearEnd

end
end

-- Main Shear Evaluation
section

/-! # The simultaneous linear passes compute the recursive rank product -/
set_option autoImplicit false
set_option maxHeartbeats 550000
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
variable {v R d n w p m k t i j : ℕ} {τ : ℝ}
variable {f g h l e u z : ℕ → ℕ}
open OriginalAlphabet.WalkPrinter (power_fast)
variable {I : Type} {M : ℕ} {F : ℕ → ℕ} {a : ℕ → ℤ}

theorem capacity (hr : v^2 ≤ R) (ht : t≤k) :
    R^(k-t)*(v^t)^2 ≤ R^k := by
  rw [pow_right_comm v t 2]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr t)).trans
    (by rw [← pow_add,Nat.sub_add_cancel ht])

theorem lanes (hR : 0<R) (k : ℕ) : 0<R^k := pow_pos hR _

def below (hR : 0<R) (a : Fin R → ZMat v) (k : ℕ) (X : Bank (R^k) w) :=
  iterateRows (lanes hR k) (down hR a k) X

def bottom (hR : 0<R) (a b : Fin R → ZMat v) (k : ℕ) (X Y : Bank (R^k) w) : Bank (R^k) w :=
  fun i => below hR a k X k i * below hR b k Y k i

def above (hR : 0<R) (hv : 0<v) (a b c : Fin R → ZMat v) (k : ℕ)
    (X Y : Bank (R^k) w) :=
  iterateRows (lanes hR k) (up hv c k) (bottom hR a b k X Y)

theorem child (hr : v^2 ≤ R) (hR : 0<R) (a : Fin R → ZMat v)
    (X : Bank (R^k) w) (ht : t+1≤k) (hj : j < R^(k-(t+1))) (r : Fin R) :
    view (lanes hR k) (v^t) (R*j+r.val) (below hR a k X (k-t)) =
      ModularProduct.block (a r)
        (view (lanes hR k) (v^(t+1)) j (below hR a k X (k-(t+1)))) := by

  have hu : R*R^(k-(t+1))=R^(k-t) := by rw [← pow_succ',show k-(t+1)+1=k-t by omega]
  have he : below hR a k X (k-t) = applyRows (lanes hR k) (branch hR a (v^t))
      (below hR a k X (k-(t+1))) := by
    rw [show k-t=k-(t+1)+1 by omega,below,iterateRows,down,
      show k-(k-(t+1)+1)=t by omega]
  rw [he]
  exact branch_apply (lanes hR k) hR a _ hj (by rw [hu]; exact capacity hr (by omega)) r

theorem induction_layer (hr : v^2 ≤ R) (hR : 0<R) (hv : 0<v) (a b c : Fin R → ZMat v)
    (X Y : Bank (R^k) w) (ht : t≤k) (hj : j < R^(k-t)) :
    view (lanes hR k) (v^t) j (above hR hv a b c k X Y t) =
      ModularProduct.recursive a b c w t
        (view (lanes hR k) (v^t) j (below hR a k X (k-t)),
         view (lanes hR k) (v^t) j (below hR b k Y (k-t))) := by
  induction t generalizing j with
  | zero =>
    rw [ModularProduct.recursive,above,iterateRows]
    rfl
  | succ t ih =>
    have hu : R*R^(k-(t+1))=R^(k-t) := by rw [← pow_succ',show k-(t+1)+1=k-t by omega]

    have hj' (r : Fin R) : R*j+r.val < R^(k-t) := by
      rw [← hu]
      refine (Nat.add_lt_add_left r.isLt (R*j)).trans_le ?_
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hj
    have he : above hR hv a b c k X Y (t+1) = applyRows (lanes hR k)
        (collect hv c (v^t)) (above hR hv a b c k X Y t) := by
      rw [above,iterateRows,up,min_eq_left (show t≤k by omega)]
    rw [he,collect_apply _ hv c _ hj (capacity hr ht),ModularProduct.recursive]
    apply congrArg (ModularProduct.merge c)
    funext r
    rw [ih (by omega) (hj' r),child hr hR a _ ht hj r,child hr hR b _ ht hj r]

theorem evaluation (hr : v^2 ≤ R) (hR : 0<R) (hv : 0<v) (a b c : Fin R → ZMat v)
    (X Y : Bank (R^k) w) :
    view (lanes hR k) (v^k) 0 (above hR hv a b c k X Y k) =
      ModularProduct.recursive a b c w k
        (view (lanes hR k) (v^k) 0 X,view (lanes hR k) (v^k) 0 Y) := by
  simpa only [Nat.sub_self,below,iterateRows] using
    induction_layer hr hR hv a b c X Y (Nat.le_refl k) (show 0 < R^(k-k) from pow_pos hR _)

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Fixed Base
section

/-! # Explicit local diagonal values from the directional contexts -/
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
variable {n m N w a b j k t u z : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {F : ∀ q, BinaryMap (f q) (g q)} {G : ∀ q, BinaryMap (g q) (h q)}
variable {H : ∀ q, BinaryMap (f q) (h q)}
variable {P : BinaryMap n m} {Q : BinaryMap m k} {R : BinaryMap n k}
variable {x : Bits n} {y : Bits m} {z' : Bits k}

open CBuildFixed (p Word evalInput rawInput powerWord monomial expansion summand invWord raw)
open CFourNumeric (degree)
open CFourCoeff (Deg)
open CFourSlots (Code)
open ElementaryFixed (quant mul ofNatWord)
open ElementarySize (IsPolynomial const)
open CBuildLists (Context)
open SchurCode (pack)
variable {L : ℕ} {L' K' A' : ℕ → ℕ} {c' b' : ℕ → Bool}
variable {s' : ∀ q, Code (L' q)} {a' : ∀ q, Deg (L' q)}

namespace PositiveFixed

def deltaMap (L : ℕ) (c : Bool) : slotFamily L := fun b s =>
  (subMap L).comp (((evalMap L).comp (positiveEvalArgs L true c b s)).pair
    ((evalMap L).comp (positiveEvalArgs L false c b s)))

def deltaFee (L : ℕ) :=
  (positiveEvalArgsFee L+(evalMap L).count)+(positiveEvalArgsFee L+(evalMap L).count)+(subMap L).count

theorem deltaMap_count (L : ℕ) (c b : Bool) (s : Code L) :
    (deltaMap L c b s).count = deltaFee L := by
  change ((positiveEvalArgs L true c b s).count+(evalMap L).count)+
    ((positiveEvalArgs L false c b s).count+(evalMap L).count)+(subMap L).count = _
  rw [positiveEvalArgs_count,positiveEvalArgs_count]
  rfl

theorem deltaMap_run (L : ℕ) (c b : Bool) (s : Code L) (x : Context L) :
    ComputesBits (deltaMap L c b s) (positiveContextBits x)
      (code (shifted L c (b,s) x - center L (b,s) x)) := by
  have h := positiveEvalArgs_run L true c b s x
  have g := positiveEvalArgs_run L false c b s x
  have u := (evalMap_run (CBuildPower.evalArgs L c b s (x b).1)).comp h
  have v := (evalMap_run (CBuildPower.evalZero L b s (x b).1)).comp g
  exact (subMap_run _ _).comp (u.pair v)

theorem deltaMap_print (hL : Small L') (hc : Fast c') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    WordPrinted (fun q => deltaMap (L' q) (c' q) (b' q) (s' q)) := by
  have h (t : Bool) :=
    (evalMap_print hL).comp (positiveEvalArgs_print hL (fast_const t) hc hb hs)
  exact (subMap_print hL).comp ((h true).pair (h false))

theorem deltaFee_cost : IsPolynomial deltaFee :=
  let d := positiveEvalArgs_cost.add evalMap_cost
  (d.add d).add subMap_cost

theorem deltaFee_fast (hL : Small L') : Fast (fun q => deltaFee (L' q)) :=
  let d := nplus (positiveEvalArgsFee_fast hL) (evalMap_print hL).printed.count
  nplus (nplus d d) (subMap_print hL).printed.count

def logsMap (L : ℕ) (c : Bool) : localMap L :=
  slotsMap (deltaMap L c) (deltaFee L) (fun b s => (deltaMap_count L c b s).le)

theorem logsMap_run (L : ℕ) (c : Bool) (x : Context L) :
    ComputesBits (logsMap L c) (positiveContextBits x) (code (logs L c x)) :=
  slotsMap_run (u:=fun t => shifted L c t x - center L t x) _ (fun b s => deltaMap_run L c b s x)

theorem logsMap_print (hL : Small L') (hc : Fast c') :
    WordPrinted (fun q => logsMap (L' q) (c' q)) := by
  have hu := TMPair.unpair.fst
  apply slotsMap_print (D:=fun q => deltaMap (L' q) (c' q)) hL (deltaFee_fast hL)
  intro b
  exact deltaMap_print (s':=fun q : ℕ => slotAt (L' q.unpair.1) q.unpair.2)
    (hL.comp hu) (hc.comp hu) (fast_const b) (slotAt_fast (hL.comp hu) TMPair.unpair.snd)

end PositiveFixed

open PositiveFixed

def positiveBase (L : ℕ) (c : Bool) : BinaryMap (positiveContextWidth L) (CBuildFixed.w L) :=
  (positiveExpMap L).comp (logsMap L c)

def positiveBaseFee (L : ℕ) := PositiveFixed.slotsFee L (PositiveFixed.deltaFee L)+(positiveExpMap L).count

theorem positiveBase_count (L : ℕ) (c : Bool) : (positiveBase L c).count = positiveBaseFee L :=
  rfl

theorem positiveBase_cost : IsPolynomial positiveBaseFee :=
  (slotsFee_cost deltaFee_cost).add positiveExpMap_cost

theorem positiveBase_run (L : ℕ) (c : Bool) (x : Context L) :
    ComputesBits (positiveBase L c) (positiveContextBits x) (code (PositiveFixed.base L c x)) :=
  (positiveExpMap_run L _).comp (logsMap_run L c x)

theorem positiveBase_print (hL : Small L') (hc : Fast c') :
    BinaryPrinted (fun q => positiveBase (L' q) (c' q)) :=
  (positiveExpMap_print hL).comp (logsMap_print hL hc).printed (PS.context_fast hL.binary)
    (width_small hL).binary

theorem positiveBaseFee_fast (hL : Small L') : Fast (fun q => positiveBaseFee (L' q)) :=
  (positiveBase_print hL (fast_const false)).count

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Merge TM
section

/-! # Uniform merge operations with explicit moment and coordinate projections -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open NandCompiler (ket join)
open BitCircuit (code width)
open CBuildBase (Tick Time Power Powers SlotState SiteInfo RawInput)
open CBuildLists (Half Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
variable {n d w k m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

namespace PS

theorem live_print (f : ℕ → ℕ) : BinaryPrinted (fun q => live (f q)) :=
  BinaryPrinted.fst (fun _ => Nat.succ_pos 0) _
theorem info_print (f : ℕ → ℕ) : BinaryPrinted (fun q => info (f q)) :=
  BinaryPrinted.snd (fast_const 1) (fun _ => site_pos _)
theorem readTick_print (f : ℕ → ℕ) : BinaryPrinted (fun q => readTick (f q)) :=
  BinaryPrinted.fst (fun _ => tick_pos _) _
theorem readPowers_print (hf : Fast f) : BinaryPrinted (fun q => readPowers (f q)) :=
  BinaryPrinted.snd (tick_fast hf) (fun _ => powers_pos _)

theorem mergeNew_print (hf : Fast f) : BinaryPrinted (fun q => mergeNew (f q)) := by
  have hs := slot_fast hf
  have hu := nplus hs hs
  have hm := site_fast hf
  have hw := powers_fast hf
  have hx := (info_print f).comp (BinaryPrinted.fst (fun _ => slot_pos _) _) hu hs
  have hy := (info_print f).comp (BinaryPrinted.snd hs (fun _ => slot_pos _)) hu hs
  exact (positiveFlag_print hu true).pair (((readTick_print f).comp hx hu hm).pair
    ((plusAll_print hf).comp (((readPowers_print hf).comp hy hu hm).pair
      ((readPowers_print hf).comp hx hu hm) hu hw) hu (nplus hw hw)) hu (tick_fast hf)) hu (fast_const 1)

theorem merge_print (hf : Fast f) : BinaryPrinted (fun q => merge (f q)) := by
  have hs := slot_fast hf
  have hu := nplus hs hs
  have hm := nplus (fast_const 1) hu
  have hp := BinaryPrinted.snd (fast_const 1) (fun q =>
    Nat.add_pos_left (slot_pos (f q)) (positiveSlotWidth (f q)))
  exact positiveChoose_print hm hs (BinaryPrinted.fst (fun _ => Nat.succ_pos 0) _)
    ((mergeNew_print hf).comp hp hm hu)
    ((BinaryPrinted.snd hs (fun _ => slot_pos _)).comp hp hm hu)

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix
section

/-! # Explicit degree-eight polynomial gate bounds for both local kernel circuits -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join)
open CTwoDet (Words)
open scoped Classical
variable {n m N k t s r w z i j d a b c p L : ℕ} {v : ℕ → Bool}
variable {X Y Z : ℕ → ℕ} {x y : BitVec w} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}

open PMCharge (num arg)
variable {q : ℕ}

theorem pmCombine_bound (hr : PMCharge q r 1 1) (hw : PMCharge q w 1 1) :
    PMCharge q (2+pmCFee r w) 170000000 8 := by
  have hq := hr.pos
  have hv := pmV_bound hr hw
  have hm := (((hv.prod.add hv.sum).mul hr).mul hr).mul hr
  have hd := pmDiv_bound hv (hw.more (by decide) le_rfl)
  have hu := (hw.mulNum 2).add (num hq 4)
  have ht := ((hd.add (hu.diff.add (hu.mulNum 4))).mul hr).mul hr
  have hh := (num hq 2).add ((pmInverse_bound hr hw).add ((hm.add hm).add ht))
  exact hh.more (by decide) le_rfl

theorem pmAnswer_bound (hr : PMCharge q r 1 1) (hw : PMCharge q w 1 1) (hl : PMCharge q L 1 1) :
    PMCharge q (2+pmAFee r w L) 170000000 8 := by
  have hq := hr.pos
  have hv := pmV_bound hr hw
  have hp := (hl.mulNum 12).add (num hq 1)
  have hd := pmDiv_bound hv hp
  have hu := (num hq 1).add (((hv.add hp).add (num hq 1)).mulNum 7)
  have hm := (hp.add (num hq 1)).mulNum 4
  have hh := (num hq 2).add ((pmInverse_bound hr hw).add (hd.add (hu.add (hm.add hm))))
  exact hh.more (by decide) le_rfl

theorem pmProduct_bound (hr : 0<r) (w : ℕ) :
    (pmProduct hr w).count ≤ 170000000*(r+w+1)^8 := by
  have hq : 0<r+w+1 := Nat.succ_pos _
  exact (pmCombine_bound (arg hq (show r≤r+w+1 by omega)) (arg hq (show w≤r+w+1 by omega))).le

theorem pmFinish_bound (w L : ℕ) (a b : Fin r) :
    (pmFinish w L a b).count ≤ 170000000*(r+w+L+1)^8 := by
  have hq : 0<r+w+L+1 := Nat.succ_pos _
  exact (pmAnswer_bound (arg hq (show r≤r+w+L+1 by omega)) (arg hq (show w≤r+w+L+1 by omega))
    (arg hq (show L≤r+w+L+1 by omega))).le

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Accept
section

/-! # Signed arithmetic and the real acceptance predicate agree for every coin -/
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

theorem rfExam_accept (hv : StripColumn n a V) (i b j : ℕ) (f : Bool) (ht : t<2^p) :
    ExprFlag (rfExamInputs V n a b p i j t f) rfAccept
      (radicalTest (rfNum V n (V i) b) (rfDen V n b) (2^p) t) := by
  let U := rfExamInputs V n a b p i j t f
  let D := rfDen V n b
  let M := rfNum V n (V i) b
  have hb := rfExam_den V n a b p i j t f
  have hn := rfExam_num hv i b p j t f
  have hs : ExprVal U (.var .trial) (t:ℤ) := (BitVec.ofInt_natCast _ _).symm
  have hq : ExprVal U (.var .limit) ((2^p:ℕ):ℤ) := (BitVec.ofInt_natCast _ _).symm
  obtain ⟨h₁,h₂⟩ := rfExam_size hv i b
  have hw : 0<rfWidth a b p := by have := (rfWidth_large a b p).1;omega
  have hd : SmallInt (rfWidth a b p) D := by
    simpa only [Nat.cast_one,one_mul,D,rfWidth] using judge_small h₂ (show 1≤2^p from one_le_pow₀ (by decide))
  have he := eAnd_val (eLt hw (eZero U) hb (small_zero _) hd)
    (eLt hw (eMul (eMul hs hs) hb) (eMul (eMul hq hq) hn)
      (judge_small h₂ ht.le) (judge_small h₁ le_rfl))
  have h₃ : (0:ℤ)<D ↔ D≠0 := by omega
  have h₄ : (t:ℤ)*t*D < (↑(2^p:ℕ):ℤ)*↑(2^p:ℕ)*M ↔ t^2*D < (2^p)^2*M := by
    simp only [sq]
    norm_cast
  unfold rfAccept radicalTest
  convert he using 1
  exact and_congr h₃.symm h₄.symm

theorem rfReg_fits (a b p : ℕ) : a≤rfWidth a b p-1 := by
  simp only [rfWidth,judgeWidth,rfSpan,Nat.mul_one]
  omega

theorem rfFlag_value (hv : StripColumn n a V) (i b : ℕ) (f : Bool) (ht : t<2^p) (hj : j<2^a) :
    ExprFlag (rfExamInputs V n a b p i j t f) rfFlag (rfBit V n b p i j t f) := by
  let U := rfExamInputs V n a b p i j t f
  have hf : ExprFlag U (.var .coin) (f=true) := by
    cases f <;> simp [ExprFlag,ExprVal,exprEval,U,rfExamInputs]
  have h : ExprVal U (.var .register) (j:ℤ) := (BitVec.ofInt_natCast _ _).symm
  have hw : 0<rfWidth a b p := by have := (rfWidth_large a b p).1;omega
  have h₀ := eNat_eq (J:=0) hw h (eZero U)
    (hj.trans_le (Nat.pow_le_pow_right (by decide) (rfReg_fits _ _ _))) (by positivity)
  have he := eAnd_val hf (eNot_val (eAnd_val h₀ (rfExam_accept hv i b j f ht)))
  have hb : rfBit V n b p i j t f=true ↔ f=true ∧ ¬rfAccepted V n b p i j t := by
    rw [rfBit];split <;> rename_i hh <;> simp [hh]
  unfold rfFlag
  convert he using 1
  exact hb

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coin Mean
section

/-! # Exact clean entries after the coherent threshold test -/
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
theorem pcPortFit (w p : ℕ) : pcPortWidth w p ≤ pcRoom w p :=
  Nat.le_add_right _ _

theorem pcDraw_run (u : Bits (w+1)) (p : ℕ) :
    run (pcDraw w p) (basisPad (pcRoom w p) u) =
      drawScale (p+1) • ∑ z : Word p × Bool, basisPad (pcRoom w p)
        (join u (fisherDrawCode p z)) := by
  rw [pcDraw,← basisPad_trailing _ (p+1),basisPad_eq (pcPortFit w p),widen_run,
    fisherFourier]
  simp only [map_smul,map_sum,basisPad_eq (pcPortFit w p)]

theorem pcDraw_point (u : Bits (w+1)) (d : Word p × Bool) (z : Space (w+1)) :
    ⟪basisPad (pcRoom w p) (join u (fisherDrawCode p d)),run (pcDraw w p)
      (ReachPad (pcDataFit w p).le z)⟫_ℂ = drawScale (p+1) * z u := by
  rw [← NandCompiler.expand z]
  simp only [map_sum,map_smul,inner_sum,inner_smul_right,← basisPad_eq,pcDraw_run,
    basisPad_delta (pcPortFit w p),join_eq,(fisherDrawCode p).injective.eq_iff]
  simp [ite_and,ket,mul_comm, Pi.single_apply]

theorem pcKick (x : BitVec w) (f : Bool) (t : Word p) (c : Bool) :
    run (kick (pcMap w p)) (basisPad (pcRoom w p) (pcDeck x f t c)) =
      (boolPhase (pcBit x f t c):ℂ) • basisPad (pcRoom w p) (pcDeck x f t c) := by
  rw [basisPad_eq (pcPortFit w p),ReachPad_add,NandCompiler.clean_ket]
  exact kick_run (pcMap_run x f t c)

def pcRad (x : BitVec w) (f : Bool) (p : ℕ) :=
  radicalAverage (pcNumer x f) (pcDenom w) (2^p)

theorem pcMean (x : BitVec w) (f : Bool) (p : ℕ) :
    ((2:ℂ)^(p+1))⁻¹ * (∑ t : Word p, ∑ c : Bool, (boolPhase (pcBit x f t c):ℂ)) =
      (pcRad x f p:ℂ) := by
  have h (t : Word p) : ∑ c : Bool, (boolPhase (pcBit x f t c):ℂ) =
      2 * (if radicalTest (pcNumer x f) (pcDenom w) (2^p) t.val then (1:ℂ) else 0) := by
    by_cases ht : radicalTest (pcNumer x f) (pcDenom w) (2^p) t.val <;>
      norm_num [Fintype.sum_bool,boolPhase,pcBit,ht]
  unfold pcRad radicalAverage
  simp only [h,← Finset.mul_sum,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_pow,Complex.ofReal_ofNat,Nat.cast_pow,Nat.cast_ofNat,Complex.ofReal_zero,Complex.ofReal_one,
    apply_ite Complex.ofReal]
  rw [pow_succ, Fin.sum_univ_eq_sum_range (fun t =>
    if radicalTest (pcNumer x f) (pcDenom w) (2^p) t then (1:ℂ) else 0)]
  field_simp

theorem pcKick_entry (x : BitVec w) (f : Bool) (t : Word p) (c : Bool)
    (z : Space (w+1)) :
    ⟪basisPad (pcRoom w p) (pcDeck x f t c),run (kick (pcMap w p))
      (run (pcDraw w p) (ReachPad (pcDataFit w p).le z))⟫_ℂ =
    (boolPhase (pcBit x f t c):ℂ) * (drawScale (p+1) *
      z (pcLabel x f)) := by
  let b := basisPad (pcRoom w p) (pcDeck x f t c)
  let U := run (kick (pcMap w p))
  have hi : U.symm b = (boolPhase (pcBit x f t c):ℂ) • b := by
    apply U.injective
    rw [LinearIsometryEquiv.apply_symm_apply,map_smul,
      show U b = (boolPhase (pcBit x f t c):ℂ) • b from pcKick x f t c,smul_smul]
    cases pcBit x f t c <;> simp [boolPhase]
  change ⟪b,U _⟫_ℂ = _
  rw [← LinearIsometryEquiv.symm_symm U,← LinearIsometryEquiv.inner_map_eq_flip,hi,inner_smul_left]
  unfold b pcDeck
  rw [← fisherDrawCode_value,pcDraw_point,Complex.conj_ofReal]

theorem pcBlock (x : BitVec w) (f : Bool) (p : ℕ) (z : Space (w+1)) :
    let u := pcLabel x f
    ⟪basisPad (pcRoom w p) u,
      run (dagger (pcDraw w p)) (run (kick (pcMap w p))
        (run (pcDraw w p) (ReachPad (pcDataFit w p).le z)))⟫_ℂ =
    (pcRad x f p:ℂ) * z u := by
  dsimp only
  rw [run_dagger,← LinearIsometryEquiv.inner_map_eq_flip,pcDraw_run,
    Fintype.sum_prod_type,inner_smul_left,← pcMean,← drawScale_sq]
  simp only [sum_inner,fisherDrawCode_value,← pcDeck.eq_def,pcKick_entry,← Finset.sum_mul,Complex.star_def]
  ring

end FourierSchur.SmallUniform

end
end

-- Main Dag Digits
section

/-! The input coordinates are doubled and centred on the exact unsigned grid. -/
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

open LinearOccupationDAG (digit digits)
open PositiveElementary (initial_safe initial_fast)

def liftWord (n p : ℕ) : BinaryMap n (widthOf p) where
  count := 2
  rows := firstPair
  out := shifted n p (zeroHigh n n id)
  pos := width_pos p
  safe := firstPair_safe n
  ready := shifted_safe (by omega : n < n+2)
    (zeroHigh_safe (by omega) (initial_safe n) (widthOf p)) p

theorem liftWord_run (p : ℕ) (x : BitVec n) :
    ComputesBits (liftWord n p) (code x) (code (ofNatWord p x)) := by
  intro v hx h
  have hz := firstPair_run h
  have he := shifted_stores hz (zeroHigh_stores hz (stores_code.mpr (reads_seq hx)) (widthOf p)) p
  rw [BitVec.shiftLeft_eq_mul_twoPow,CTwoPackFixed.pow_int] at he
  exact stores_code.mp he

theorem liftWord_print (hn : Fast N) (hp : Small P) :
    WordPrinted (fun q => liftWord (N q) (P q)) := by
  have he := hn.comp TMPair.unpair.fst
  have ha := hp.binary.comp TMPair.unpair.fst
  exact ⟨hn,(width_small hp).binary,fast_const 2,firstPair_fast,
    shifted_fast he ha (zeroHigh_fast he he initial_fast)⟩

def center (n p : ℕ) := ofNatWord p (BitVec.ofNat n (2^n-1))

theorem center_fast (hn : Small N) (hp : Small P) :
    Fast (fun q => (center (N q) (P q)).toNat) := by
  have hw := width_small hp
  have he := A2TMSqrt.power hn
  have hd := A2TMSqrt.power hw
  have ht := TMDiv.nat_mod.comp ((nat_sub.comp (he.pair (fast_const 1))).pair he)
  have hx := TMDiv.nat_mod.comp (ht.pair hd)
  have hi := intWord_fast hw ((Exact.two.pow hp).floor)
  have h (p : ℕ) : ⌊(2:ℝ)^p⌋ = (2:ℤ)^p := by
    exact_mod_cast Int.floor_intCast ((2:ℤ)^p) (R:=ℝ)
  simp only [h] at hi
  simp only [center,ofNatWord,BitVec.toNat_mul,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  exact TMDiv.nat_mod.comp ((nat_mul.comp (hx.pair hi)).pair hd)

def digitMap (n p : ℕ) : BinaryMap n (widthOf p) :=
  let w := liftWord n p
  (subMap p).comp (((addMap p).comp (w.pair w)).pair (constant n p (center n p)))

theorem digitMap_run (p : ℕ) (x : BitVec n) :
    ComputesBits (digitMap n p) (code x) (code (digit p x)) := by
  have h := liftWord_run p x
  have ha := (addMap_run (ofNatWord p x) (ofNatWord p x)).comp (h.pair h)
  exact (subMap_run (ofNatWord p x + ofNatWord p x) (center n p)).comp
    (ha.pair (constant_run (code x) (center n p)))

theorem digitMap_print (hn : Small N) (hp : Small P) :
    WordPrinted (fun q => digitMap (N q) (P q)) := by
  have h := liftWord_print hn.binary hp
  have ha := (addMap_print hp).comp (h.pair h)
  exact (subMap_print hp).comp (ha.pair (constant_print
    (X:=fun q => center (N q) (P q)) hn.binary hp (center_fast hn hp)))

end MainDag

end FourierSchur.SmallUniform

end
end

-- Main Dag Gaussian
section

/-! The Gaussian seed is formed from the physical input and exact two-field constants. The selected exponent is the binary word for the repeated squaring count. -/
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

open LinearOccupationEval (rep seed gaussian factor)
open LinearOccupationError (round starWord)

def seedMap (p l : ℕ) : BinaryMap (span p) (span p) :=
  let a := identity (span_pos p)
  let t := timesC p
  let z := t.comp (a.pair (starC p))
  let y := t.comp (z.pair (constC (span p) p (LinearOccupationError.round p (factor l))))
  (subC p).comp ((constC (span p) p (ElementaryPower.one p)).pair y)

theorem seedMap_run (l : ℕ) (x : C p) :
    ComputesBits (seedMap p l) (code x) (code (seed l x)) := by
  let y := LinearOccupationError.round p (factor l)
  have hz := (timesC_run x (starWord x)).comp
    ((identity_run (span_pos p) (code x)).pair (starC_run x))
  have hy := (timesC_run (cmul x (starWord x)) y).comp (hz.pair (constC_run (code x) y))
  exact (subC_run (ElementaryPower.one p) (cmul (cmul x (starWord x)) y)).comp
    ((constC_run (code x) (ElementaryPower.one p)).pair hy)

theorem seedMap_print (hp : Small P) (hl : Small L) :
    WordPrinted (fun q => seedMap (P q) (L q)) := by
  have hw := span_fast hp
  have ht := timesC_print hp
  have hz := ht.comp ((identity_print hw (fun _ => span_pos _)).pair (starC_print hp))
  have hy := ht.comp (hz.pair (factor_print hw hp hl))
  exact (subC_print hp).comp ((one_print hw hp).pair hy)

def gauss (p l : ℕ) : BinaryMap (span p) (span p) :=
  (power p (l+1)).comp ((seedMap p l).pair
    (positiveConst (span p) (Nat.succ_pos l) (2^l)))

theorem gauss_run (l : ℕ) (x : C p) :
    ComputesBits (gauss p l) (code x) (code (gaussian l x)) :=
  (power_run (seed l x) (rep l)).comp
    ((seedMap_run l x).pair (positiveConst_run (code x) (Nat.succ_pos l) (2^l)))

theorem gauss_print (hp : Small P) (hl : Small L) :
    WordPrinted (fun q => gauss (P q) (L q)) := by
  have hw := span_fast hp
  have h := nplus hl.binary (fast_const 1)
  have hz : WordPrinted (fun q => positiveConst (span (P q)) (Nat.succ_pos (L q)) (2^(L q))) :=
    ⟨hw,h,positiveConst_print hw (fun _ => Nat.succ_pos _) (A2TMSqrt.power hl)⟩
  exact (power_print hp h).comp ((seedMap_print hp hl).pair hz)

def seedFee (p : ℕ) :=
  let a := (timesC p).count
  let z := 0+(starC p).count+a
  4+(z+4+a)+(subC p).count

def gaussFee (p l : ℕ) := seedFee p+2+powerFee p (l+1)

theorem seedMap_count (p l : ℕ) : (seedMap p l).count = seedFee p := rfl
theorem gauss_count (p l : ℕ) : (gauss p l).count = gaussFee p l := rfl

theorem seedFee_cost : IsPolynomial seedFee := by
  have hz := ((const 0).add starC_cost).add timesC_cost
  exact ((const 4).add ((hz.add (const 4)).add timesC_cost)).add subC_cost

theorem gauss_cost (hp : IsPolynomial P) (hl : IsPolynomial L) :
    IsPolynomial (fun q => gaussFee (P q) (L q)) :=
  ((substitute seedFee_cost hp).add (const 2)).add (power_cost hp (hl.add (const 1)))

end MainDag

end FourierSchur.SmallUniform

end
end

-- Main Horner Fold
section

/-! # Input-preserving Horner iterations with printed coefficients -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform MainShear
open NandCompiler (ket join)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open ShearGatesWords ShearGatesHorner ShearGatesTaylor ShearGatesNumbers
open scoped Classical
variable {n w p q b d κ m k t : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}

def step (F : Family τ) (hn : 0<n) (hp : 0<p) (hw : 0<w) (κ d i : ℕ) :
    BinaryMap (size n p + size n w) (size n w) :=
  (vector .plus hn hw).comp ((diagonal hn hw _ (coef κ d i)).pair
    ((mult F hn hw).comp ((imaginary hn hp hw).comp (BinaryMap.fst (sz hn hp) _) |>.pair
      (BinaryMap.snd _ (sz hn hw)))))

def process (F : Family τ) (hn : 0<n) (hp : 0<p) (hw : 0<w) (κ d : ℕ) :
    BinaryMap (size n p) (size n w) :=
  (diagonal hn hw _ 0).fold (step F hn hp hw κ d)
    (step F hn hp hw κ d 0).count (depth κ) (fun _ => le_rfl)

def partialValue (κ d : ℕ) (x : Block n p) (i : ℕ) :=
  horner κ d (read x) i (depth κ - i)

theorem step_run (F : Family τ) (hn : 0<n) (hp : 0<p) (hw : 0<w) (κ d i : ℕ) (hi : i < depth κ)
    (x : Block n p) :
    ComputesBits (step F hn hp hw κ d i) (join (block x) (block (pack w (partialValue κ d x i))))
      (block (pack w (partialValue κ d x (i+1)))) := by

  have he : partialValue κ d x (i+1) =
      constant n (coef κ d i) + zmul (timesI (read x)) (partialValue κ d x i) := by
    unfold partialValue coef A2TMHorner.word
    rw [horner,show depth κ - (depth κ - (i+1)) = i+1 by omega,
      show depth κ - (i+1) + 1 = depth κ - i by omega]
  rw [he,pack_add,← bmul_pack]
  exact (plus_run hn hw _ _).comp ((diagonal_run hn hw _ _ (coef_nonneg κ d i)).pair
    ((mult_run F hn hw _ _).comp (((imaginary_run hn hp hw x).comp
      (ComputesBits.fst (sz hn hp) _ _)).pair (ComputesBits.snd (sz hn hw) _ _))))

theorem process_run (F : Family τ) (hn : 0<n) (hp : 0<p) (hw : 0<w) (κ d : ℕ) (x : Block n p) :
    ComputesBits (process F hn hp hw κ d) (block x) (block (prepare κ d w x)) := by
  have he : prepare κ d w x = pack w (partialValue κ d x (depth κ)) := by
    rw [partialValue,Nat.sub_self]; rfl
  rw [he]
  apply ComputesBits.fold (u:=fun i => block (pack w (partialValue κ d x i)))
  · have h : partialValue κ d x 0 = constant n 0 := by simp [partialValue,horner,constant]; rfl
    rw [h]
    exact diagonal_run hn hw _ 0 le_rfl
  · exact fun i hi => step_run F hn hp hw κ d i hi x

theorem step_print (F : Family τ) (hf : Fast f) (hp : Fast h) (hw : Small g)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<h a) (h₂ : ∀ a, 0<g a)
    (hκ : Small e) (hd : Small l) (hi : Fast u) :
    WordPrinted (fun a => step F (hn a) (h₁ a) (h₂ a) (e a) (l a) (u a)) := by

  have hx := zf hf hp
  have hy := zf hf hw.binary
  have hc := diagonal_print hf hw.binary (nplus hx hy) hn h₂ (coef_fast hκ hd hi)
  have hj := imaginary_print hf hp hw.binary hn h₁ h₂
  exact (vector_print .plus hf hw.binary hn h₂).comp
    (hc.pair ((mult_print F hf hw hn h₂).comp
      ((hj.comp (WordPrinted.fst hx hy (fun a => sz (hn a) (h₁ a)))).pair
        (WordPrinted.snd hx hy (fun a => sz (hn a) (h₂ a))))))

theorem process_print (F : Family τ) (hf : Fast f) (hp : Fast h) (hw : Small g)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<h a) (h₂ : ∀ a, 0<g a)
    (hκ : Small e) (hd : Small l) :
    WordPrinted (fun a => process F (hn a) (h₁ a) (h₂ a) (e a) (l a)) := by
  have hx := zf hf hp
  have hy := zf hf hw.binary
  have hc := diagonal_print hf hw.binary hx hn h₂ (fast_const (0:ℤ))
  have hs := step_print F hf hp hw hn h₁ h₂ hκ hd (fast_const 0)
  have ha := TMPair.unpair.fst
  refine ⟨hx,hy,hc.printed.fold hx hy hs.printed.count (A2TMHorner.depth_small hκ).binary _ ?_⟩
  exact (step_print F (hf.comp ha) (hp.comp ha) (hw.comp ha) (fun _ => hn _) (fun _ => h₁ _)
    (fun _ => h₂ _) (hκ.comp ha) (hd.comp ha) TMPair.unpair.snd).printed

end FourierSchur.MainHorner

end
end

-- Main Shear End Encoder
section

/-! # Reindexing actual count inputs without padding over labels -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.MainShearEnd

open Model Finset Real
open ShearGatesReference (Levels)
open LinearOccupationParallel
open ShearEndEncoder (threshold threshold_bound room spare)

variable {n κ t : ℕ} {A c L : ℝ}

def Tested (s : Finset (Levels n)) (δ : ℝ) (J : Circuit (SumWidth n κ t)) : Prop :=
  ∀ x : Levels n → ℂ, ‖run J (start κ t s x) - stored κ t s x‖ ≤
    δ * Real.sqrt (∑ u ∈ s, ‖x u‖^2)

def extendBy (s : Finset (Levels n)) (x : Levels n → ℂ) (v : Labels (modes n)) :=
  ∑ u ∈ s, if label u = v then x u else 0

theorem inject (hn : 1 ≤ n) {s : Finset (Levels n)} (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2) :
    Set.InjOn (label (n:=n)) s := by
  exact fun u hu v hv => label_inj hn u v (hs u hu) (hs v hv)

theorem extension (hn : 1 ≤ n) {s : Finset (Levels n)} (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2)
    (x : Levels n → ℂ) (u : Levels n) (hu : u ∈ s) : extendBy s x (label u) = x u := by
  rw [extendBy, sum_eq_single_of_mem u hu,if_pos rfl]
  exact fun v hv hne => if_neg fun hh => hne (inject hn hs hv hu hh)

theorem reindex {X : Type} [AddCommMonoid X] (hn : 1 ≤ n)
    {s : Finset (Levels n)} (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2)
    (x : Levels n → ℂ) (f : Labels (modes n) → ℂ → X) :
    ∑ v ∈ s.image label, f v (extendBy s x v) = ∑ u ∈ s, f (label u) (x u) := by
  rw [sum_image (inject hn hs)]
  exact sum_congr rfl fun u hu => by rw [extension hn hs x u hu]

theorem tested_of_run (hn : 1 ≤ n) (hL : 1 ≤ L)
    (s : Finset (Levels n)) (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2)
    (J : Circuit (SumWidth n κ t))
    (he : ∀ α : Labels (modes n) → ℂ,
      ‖run J (∑ x ∈ s.image label, α x • GridFlagAux.branch (MainCount.label x)
          (ExactThree.ket (ExactThree.zeroBits (N (modes n) κ+t)))) -
        GridFlagAux.branch (ExactThree.zeroBits (B (modes n)))
          (clean (N (modes n) κ) t (∑ x ∈ s.image label, α x • MainCount.output κ x))‖ ≤
          exp (-(A+2)*L) * Real.sqrt (∑ x ∈ s.image label, ‖α x‖^2)) :
    Tested (κ:=κ) (t:=t) s (exp (-A*L)/5) J := by
  intro x
  have h := he (extendBy s x)
  have h₁ := reindex hn hs x (fun v y => y • GridFlagAux.branch (MainCount.label v)
    (ExactThree.ket (ExactThree.zeroBits (N (modes n) κ + t))))
  have h₂ := reindex hn hs x (fun v y => y • MainCount.output κ v)
  have h₃ := reindex hn hs x (fun _ y => ‖y‖^2)
  rw [h₁,h₂,h₃] at h
  exact h.trans (mul_le_mul_of_nonneg_right (spare hL A) (Real.sqrt_nonneg _))

end FourierSchur.MainShearEnd

end
end

-- Main Shear Label
section

/-! # Resizing a packed occupation array while inserting and removing vacuum coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 550000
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
open MainShearEnd (modes controlWidth widthAll)
open LinearOccupationParallel (Labels)
open LinearOccupationSort (bits)
open BitCircuit (width)
open ShearGatesWords (Block)
open ShearEndAction (cutoff)
open TensorPad (T)
open TensorCall (Header header)
open scoped ShearGatesPhysical
variable {A' B' C' D' E' : ℕ → ℕ}

def stretch (s z n b d i : ℕ) :=
  if i/d < n then if i%d < b then s+(b*(i/d)+i%d) else z else z

theorem stretch_safe (hs : s+n*b≤N) (hz : Z<N) (d m : ℕ) :
    Accepts N (m*d) (stretch s Z n b d) := by
  intro i hi
  unfold stretch
  split
  · rename_i hx
    split
    · rename_i hy
      refine lt_of_lt_of_le (Nat.add_lt_add_left ?_ s) hs
      refine (Nat.add_lt_add_left hy (b*(i/d))).trans_le ?_
      rw [← Nat.mul_succ,Nat.mul_comm n]
      exact Nat.mul_le_mul_left b hx
    · exact hz
  · exact hz

theorem stretch_fast (hs : Fast f) (hz : Fast g) (hn : Fast l) (hb : Fast e) (hd : Fast h) :
    TableBits (fun q => stretch (f q) (g q) (l q) (e q) (h q)) := by
  intro j hj
  have hi := TMDiv.nat_div.comp (hj.pair hd)
  have hu := TMDiv.nat_mod.comp (hj.pair hd)
  exact A2TM.choose (p:=fun q => j q/h q < l q) (nat_lt.comp (hi.pair hn))
    (A2TM.choose (p:=fun q => j q%h q < e q) (nat_lt.comp (hu.pair hb))
      (nplus hs (nplus (nprod hb hi) hu)) hz) hz

theorem stretch_run (X : Fin n → BitVec b) (Y : Fin m → BitVec d)
    (he : ∀ i : Fin m, Y i = if h : i.val < n then (X ⟨i.val,h⟩).setWidth d else 0)
    (hx : AtBits V s (pack (fun i => code (X i)))) (hz : V Z=false) :
    Reads V (stretch s Z n b d) (pack (fun i => code (Y i))) := by
  intro u
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin m × Fin d ≃ Fin _).surjective u
  rw [SchurCode.pack_bit]
  change V (stretch s Z n b d (j.val + d*i.val)) = (Y i).getLsbD j.val
  rw [Nat.add_comm j.val,stretch,Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt),
    Nat.div_eq_of_lt j.isLt,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt,he]
  split
  · rename_i hi
    split
    · rename_i hj
      have hh := hx (finProdFinEquiv ((⟨i.val,hi⟩ : Fin n),(⟨j.val,hj⟩ : Fin b)))
      rw [SchurCode.pack_bit] at hh
      change V (s+(j.val+b*i.val)) = (X ⟨i.val,hi⟩).getLsbD j.val at hh
      rw [Nat.add_comm j.val] at hh
      simp [hh,j.isLt]
    · rename_i hj
      simp [hz,j.isLt,BitVec.getLsbD_of_ge (X ⟨i.val,hi⟩) j.val (Nat.le_of_not_lt hj)]
  · simp [hz]

theorem index_eq (r j : Fin a) :
    ((MainShearEnd.order a).symm (.inl (r,j))).val = (LabelConversion.slot j r).val := rfl

theorem forward_label (ha : 2≤a) (hL : L≤a^2) (u : ↥(cutoff a L)) (i : Fin (modes a)) :
    MainShearEnd.label u.val i =
      if h : i.val < a*a then
        (TensorShear.label u ⟨i.val,h⟩).setWidth (bits (modes a)) else 0 := by
  obtain ⟨y,rfl⟩ := (MainShearEnd.order a).symm.surjective i
  rw [MainShearEnd.label,Equiv.apply_symm_apply]
  rcases y with ⟨r,j⟩|⟨r,j⟩
  · rw [index_eq,dif_pos (LabelConversion.slot j r).isLt]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,TensorShear.label_nat ha hL,BitVec.toNat_ofNat]
  · rw [MainShearEnd.order_right,dif_neg (by omega), (ShearEndAction.mem.mp u.property).2]
    rfl

theorem backward_label (ha : 2≤a) (hL : L≤a^2) (u : ↥(cutoff a L)) (i : Fin (a*a)) :
    TensorShear.label u i =
      if h : i.val < modes a then
        (MainShearEnd.label u.val ⟨i.val,h⟩).setWidth (bits (a*a)) else 0 := by
  obtain ⟨⟨j,r⟩,rfl⟩ := (finProdFinEquiv : Fin a × Fin a ≃ Fin _).surjective i
  have hi : (finProdFinEquiv (j,r)).val < modes a := ((MainShearEnd.order a).symm (Sum.inl (r,j))).isLt

  rw [dif_pos hi]
  change TensorShear.label u (LabelConversion.slot j r) =
    (MainShearEnd.label u.val ((MainShearEnd.order a).symm (Sum.inl (r,j)))).setWidth _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,MainShearEnd.label_nat (by omega)
    _ ((ShearEndAction.degree _ u.property).trans hL),Equiv.apply_symm_apply,TensorShear.label_slot,
    BitVec.toNat_ofNat]

theorem countWidth_pos (ha : 2≤a) : 0<a*a*bits (a*a) := by
  have ht : 0<a*a := Nat.mul_pos (by omega) (by omega)
  exact Nat.mul_pos ht (Nat.clog_pos (by decide) (by omega))

theorem labelWidth_pos (ha : 2≤a) : 0<modes a*bits (modes a) := by
  have ht : 0<a*a := Nat.mul_pos (by omega) (by omega)
  have hu : 0<modes a := by rw [modes,sq];omega
  exact Nat.mul_pos hu (Nat.clog_pos (by decide) (by omega))

end FourierSchur.MainShear

end
end

-- Main Shear Passes
section

/-! # Two linear descents, pointwise multiplication, and the common ascent -/
set_option autoImplicit false
set_option maxHeartbeats 550000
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
variable {v R d n w p m k t i j : ℕ} {τ : ℝ}
variable {f g h l e u z : ℕ → ℕ}
open OriginalAlphabet.WalkPrinter (power_fast)
variable {I : Type} {M : ℕ} {F : ℕ → ℕ} {a : ℕ → ℤ}

def atLane (hm : 0<m) (hw : 0<w) (i : ℕ) : BinaryMap (m*w+m*w) w :=
  let cell := BinaryMap.entry hw (clip hm i)
  let x := cell.comp (BinaryMap.fst (Nat.mul_pos hm hw) (m*w))
  let y := cell.comp (BinaryMap.snd (m*w) (Nat.mul_pos hm hw))
  (atom .times hw).comp (x.pair y)

def point (hm : 0<m) (hw : 0<w) : BinaryMap (m*w+m*w) (m*w) :=
  BinaryMap.tab (atLane hm hw) (atom .times hw).count
    (fun _ => by change 0+(atom .times hw).count ≤ _; rw [Nat.zero_add]) hm

theorem point_run (hm : 0<m) (hw : 0<w) (X Y : Bank m w) :
    ComputesBits (point hm hw) (join (frame X) (frame Y)) (frame (fun i => X i*Y i)) := by
  unfold point
  refine ComputesBits.tab _ hm (fun i => ?_)
  have hx := ComputesBits.fst (Nat.mul_pos hm hw) (frame X) (frame Y)
  have hy := ComputesBits.snd (Nat.mul_pos hm hw) (frame X) (frame Y)
  have ht := (ComputesBits.entry hw i (fun j => code (X j))).comp hx
  have hu := (ComputesBits.entry hw i (fun j => code (Y j))).comp hy
  rw [atLane,clip_val]
  exact (atom_run .times hw _ _).comp (ht.pair hu)

theorem point_print (hf : Fast f) (hg : Fast g) (hm : ∀ q, 0<f q) (hw : ∀ q, 0<g q) :
    BinaryPrinted (fun q => point (hm q) (hw q)) := by

  have hn := nprod hf hg
  have ha := nplus hn hn
  have ht := (atom_print .times hg hw).count
  have hx := TMPair.unpair.fst
  have hz := hg.comp hx
  have hi := hn.comp hx
  have hh := ha.comp hx
  have hp : ∀ q : ℕ, 0<f q.unpair.1*g q.unpair.1 := fun q => Nat.mul_pos (hm _) (hw _)
  unfold point
  refine BinaryPrinted.tab (D:=fun q => atLane (hm q) (hw q)) ha hg ht hf
    (fun q _ => by change 0+(atom .times (hw q)).count ≤ _; rw [Nat.zero_add]) hm ?_
  have he := BinaryPrinted.entry (i:=fun q : ℕ => clip (hm q.unpair.1) q.unpair.2)
    (fun q => hw q.unpair.1) hz (clip_fast (hf.comp hx) TMPair.unpair.snd (fun q => hm q.unpair.1))
  exact (atom_print .times hz (fun q => hw q.unpair.1)).comp
    ((he.comp (BinaryPrinted.fst hp _) hh hi).pair (he.comp (BinaryPrinted.snd hi hp) hh hi)
      hh hz) hh (nplus hz hz)

def passes (hR : 0<R) (hv : 0<v) (a b c : Fin R → ZMat v) (k : ℕ) (hw : 0<w) :
    BinaryMap (R^k*w+R^k*w) (R^k*w) :=
  let hm := lanes hR k
  let z := Nat.mul_pos hm hw
  let x := (stack hm hw (down hR a k) k).comp (BinaryMap.fst z (R^k*w))
  let y := (stack hm hw (down hR b k) k).comp (BinaryMap.snd (R^k*w) z)
  (stack hm hw (up hv c k) k).comp ((point hm hw).comp (x.pair y))

theorem passes_run (hR : 0<R) (hv : 0<v) (a b c : Fin R → ZMat v) (k : ℕ) (hw : 0<w)
    (X Y : Bank (R^k) w) :
    ComputesBits (passes hR hv a b c k hw) (join (frame X) (frame Y))
      (frame (above hR hv a b c k X Y k)) := by
  have hm := lanes hR k
  have hx := (stack_run hm hw (down hR a k) k X).comp
    (ComputesBits.fst (Nat.mul_pos hm hw) (frame X) (frame Y))
  have hy := (stack_run hm hw (down hR b k) k Y).comp
    (ComputesBits.snd (Nat.mul_pos hm hw) (frame X) (frame Y))
  have hh := (point_run hm hw _ _).comp (hx.pair hy)
  exact (stack_run hm hw (up hv c k) k (bottom hR a b k X Y)).comp hh

theorem passes_print (hR : 0<R) (hv : 0<v) (a b c : Fin R → ZMat v)
    (hl : Small l) (hg : Small g) (hw : ∀ q, 0<g q) :
    BinaryPrinted (fun q => passes hR hv a b c (l q) (hw q)) := by
  have hm := fun q => lanes hR (l q)
  have hz := fun q => Nat.mul_pos (hm q) (hw q)
  have hf := power_fast (fast_const R) hl
  have hn := nprod hf hg.binary
  have hh := nplus hn hn
  have hx := TMPair.unpair.fst
  have ht := (hl.comp hx).comp hx
  have hp := TMPair.unpair.snd.comp hx
  have hu (A : Fin R → ZMat v) := stack_print (D:=fun q => down hR A (l q))
    hf hg hl.binary hm hw (down_fast hR A ht hp TMPair.unpair.snd)
  have hy := stack_print (D:=fun q => up hv c (l q)) hf hg hl.binary hm hw
    (up_fast hv c ht hp TMPair.unpair.snd)
  have hd := ((hu a).comp (BinaryPrinted.fst hz _) hh hn).pair
    ((hu b).comp (BinaryPrinted.snd hn hz) hh hn) hh hn
  exact hy.comp ((point_print hf hg.binary hm hw).comp hd hh hh) hh hn

end FourierSchur.MainShear

end
end
