import FourierSchur.Uniformity.PositiveScanSite

-- Small Uniform Chronology Positive Oracle Stable
section

/-! # Stability and conditional probabilities for the explicit distribution oracle -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 1024
noncomputable section
namespace FourierSchur.SmallUniform
open scoped Classical
namespace PositiveFixed

open COneLaw CBuildBase CBuildLists CBuildBand
open CBuildBlank
open CBuild (band_ext slice change_bounds)
open Finset Interpolation
variable {m n L : ℕ} (s : Lists m n)

def systems (hN : 32*n ≤ 2^L) : Bands s (Lane L) :=
  fun b => band (sites s hN b) (weights (slice s L b))

theorem decoded (hN : 32*n ≤ 2^L) :
    CTwoBase.band (pack (contexts m L (CBuildLists.encoded s L))) = fuse s (systems s hN) := by
  apply band_ext
  · intro i q
    obtain ⟨⟨b,j⟩,rfl⟩ := s.ix.surjective i
    rw [pack,CTwoPack.diag,fuse_diag]
    rcases q with _|(_|_) <;>
      first | exact home_eq (y := slice s L b) (CBuildLists.valid s hN b) j none
            | exact home_eq (y := slice s L b) (CBuildLists.valid s hN b) j (some false)
            | exact home_eq (y := slice s L b) (CBuildLists.valid s hN b) j (some true)
  · intro i
    obtain ⟨⟨b,j⟩,rfl⟩ := s.ix.surjective i
    rw [pack,CTwoPack.lo,fuse_lo]
    exact lower_eq (y := slice s L b) (CBuildLists.valid s hN b) j
  · intro i
    obtain ⟨⟨b,j⟩,rfl⟩ := s.ix.surjective i
    rw [pack,CTwoPack.hi,fuse_hi]
    exact upper_eq (y := slice s L b) (CBuildLists.valid s hN b) j

theorem list_valid (hN : 32*n ≤ 2^L) (b : Fin s.count) :
    CBuildModel.Valid (sites s hN b) (weights (slice s L b)) :=
  PositiveFixed.valid _ _ (CBuildLists.valid s hN b)

theorem list_bounds (hN : 32*n ≤ 2^L) (b : Fin s.count) (p : Bits (s.len b))
    (U J : Finset (Fin (s.len b))) (hJ : CFourRoute.Interval J) :
    CBuildBlank.Bounds (CTwoSystem.full (systems s hN b) p U J) (CTwoSystem.scale L) :=
  change_bounds (CBuildBand.bounds _ _ J p U (list_valid s hN b) hJ)

theorem list_stable (hN : 32*n ≤ 2^L) (b : Fin s.count) :
    CTwoSystem.Stable (systems s hN b) L :=
  by
    constructor
    intro p U J h
    have hh := list_bounds s hN b p U J h
    exact ⟨hh.1,pointwise hh.2.1,pointwise hh.2.2⟩

theorem list_accurate (hN : 32*n ≤ 2^L) (b : Fin s.count)
    (p : Bits (s.len b)) (i : Fin (s.len b)) :
    |CTwoSystem.output (systems s hN b) p i (u false) v -
      estimate (s.nodes b) ((2^L:ℕ):ℝ) p (Ioi i) i| ≤ 1/((2^L:ℕ):ℝ)^20 := by
  push_cast
  have hi := CBuildOutput.accuracy _ _ (list_valid s hN b) p i
  have he := Subsingleton.elim (fun a b : Lane L => Classical.propDecidable (a=b))
    (inferInstance : DecidableEq (Lane L))
  rw [he] at hi
  exact hi

theorem correct (hN : 32*n ≤ 2^L) :
    let A := CTwoBase.band (pack (contexts m L (CBuildLists.encoded s L)))
    CTwoSystem.Stable A L ∧ ∀ p i,
      |CTwoSystem.output A p i (u false) v - COneLaw.cond s (2^L) p i| ≤ 1/(2^L:ℝ)^20 := by
  have h := precision_preserved s (systems s hN) (list_stable s hN) hN
    (u false) v (list_accurate s hN)
  push_cast at h
  rw [decoded s hN]
  exact h

theorem interval (hN : 32*n ≤ 2^L) (p : Bits m) (U J : Finset (Fin m))
    (hJ : CFourRoute.Interval J) :
    CBuildBlank.Bounds (CTwoSystem.full (CTwoBase.band (pack (contexts m L (CBuildLists.encoded s L)))) p U J)
      (CTwoSystem.scale L) := by
  rw [decoded s hN]
  exact full_bounds s _ (by unfold CTwoSystem.scale; positivity) (list_bounds s hN) p U J hJ

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Main Dag Power
section

/-! A printed fixed-point powering family for every exponent width, including the zero-bit exponent. -/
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

open ElementaryPower (ladder cpow)

def power (p b : ℕ) : BinaryMap (span p+b) (span p) :=
  (constC (span p+b) p (ElementaryPower.one p)).fold (advance p b)
    (advanceFee p) b (fun i => (advance_count p b i).le)

theorem ladder_next (x : C p) (u : BitVec b) (hi : i < b) :
    ladder (i+1) x (u >>> (b-(i+1))) =
      ElementaryPower.step x (ladder i x (u >>> (b-i))) (u.getLsbD (b-1-i)) := by
  have hu : (u >>> (b-(i+1))) >>> 1 = u >>> (b-i) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j _
    simp only [BitVec.getLsbD_ushiftRight]
    congr 1
    omega
  rw [ladder,hu,BitVec.getLsbD_ushiftRight,show b-(i+1)+0=b-1-i by omega]

theorem power_run (x : C p) (u : BitVec b) :
    ComputesBits (power p b) (join (code x) (code u)) (code (cpow x u)) := by
  have e : cpow x u = ladder b x (u >>> (b-b)) := by simp [cpow]
  rw [e]
  apply ComputesBits.fold (u:=fun i => code (ladder i x (u >>> (b-i))))
  · rw [ladder]
    exact constC_run _ _
  · intro i hi
    rw [ladder_next x u hi]
    exact advance_run x _ u hi

theorem power_print (hp : Small P) (hb : Fast B) :
    WordPrinted (fun q => power (P q) (B q)) := by
  have hw := span_fast hp
  have hn := nplus hw hb
  exact ⟨hn,hw,BinaryPrinted.fold (D:=fun q => advance (P q) (B q))
    (one_print hn hp).printed hn hw (advance_fast hp) hb (fun _ i => (advance_count _ _ i).le)
    (advance_print (hp.comp TMPair.unpair.fst) (hb.comp TMPair.unpair.fst)
      TMPair.unpair.snd).printed⟩

def powerFee (p b : ℕ) := 4+(advanceFee p + 4*span p)*b

theorem power_count (p b : ℕ) : (power p b).count = powerFee p b := rfl

theorem power_cost (hp : IsPolynomial P) (hb : IsPolynomial B) :
    IsPolynomial (fun q => powerFee (P q) (B q)) :=
  (const 4).add ((substitute (advance_cost.add ((const 4).mul span_cost)) hp).mul hb)

end MainDag

end FourierSchur.SmallUniform

end
end

-- Main Horner Blocks
section

/-! # Complex block maps and componentwise arithmetic -/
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

def duo (hp : 0<p) (hq : 0<q) (A : BinaryMap p m) (B : BinaryMap q k) : BinaryMap (p+q) (m+k) :=
  (A.comp (BinaryMap.fst hp q)).pair (B.comp (BinaryMap.snd p hq))

theorem duo_run {A : BinaryMap p m} {B : BinaryMap q k} {x : Bits p} {y : Bits q}
    {s : Bits m} {t : Bits k} (hp : 0<p) (hq : 0<q) (ha : ComputesBits A x s) (hb : ComputesBits B y t) :
    ComputesBits (duo hp hq A B) (join x y) (join s t) :=
  (ha.comp (ComputesBits.fst hp x y)).pair (hb.comp (ComputesBits.snd hq x y))

theorem duo_print {A : ∀ a, BinaryMap (f a) (g a)} {B : ∀ a, BinaryMap (h a) (l a)}
    (hp : ∀ a, 0<f a) (hq : ∀ a, 0<h a) (ha : WordPrinted A) (hb : WordPrinted B) :
    WordPrinted (fun a => duo (hp a) (hq a) (A a) (B a)) :=
  (ha.comp (WordPrinted.fst ha.input hb.input hp)).pair (hb.comp (WordPrinted.snd ha.input hb.input hq))

def combo (hn : 0<n) (hw : 0<w) (P Q : BinaryMap (size n w) (span n w)) :
    BinaryMap (size n w + size n w) (size n w) :=
  let R := BinaryMap.fst (sp hn hw) (span n w)
  let I := BinaryMap.snd (span n w) (sp hn hw)
  (P.comp (duo (sz hn hw) (sz hn hw) R R)).pair (Q.comp (duo (sz hn hw) (sz hn hw) I I))

theorem combo_run (hn : 0<n) (hw : 0<w) {P Q : BinaryMap (size n w) (span n w)}
    {x y v : Block n w}
    (hr : ComputesBits P (join (table x.1) (table y.1)) (table v.1))
    (hi : ComputesBits Q (join (table x.2) (table y.2)) (table v.2)) :
    ComputesBits (combo hn hw P Q) (join (block x) (block y)) (block v) :=
  (hr.comp (duo_run (sz hn hw) (sz hn hw) (ComputesBits.fst (sp hn hw) _ _)
    (ComputesBits.fst (sp hn hw) _ _))).pair
  (hi.comp (duo_run (sz hn hw) (sz hn hw) (ComputesBits.snd (sp hn hw) _ _)
    (ComputesBits.snd (sp hn hw) _ _)))

theorem combo_print {A B : ∀ a, BinaryMap (size (f a) (g a)) (span (f a) (g a))}
    (hf : Fast f) (hg : Fast g) (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a)
    (ha : WordPrinted A) (hb : WordPrinted B) :
    WordPrinted (fun a => combo (hn a) (hw a) (A a) (B a)) := by
  have hs := sf hf hg
  have hr := WordPrinted.fst hs hs (fun a => sp (hn a) (hw a))
  have hi := WordPrinted.snd hs hs (fun a => sp (hn a) (hw a))
  exact (ha.comp (duo_print (fun a => sz (hn a) (hw a)) (fun a => sz (hn a) (hw a)) hr hr)).pair
    (hb.comp (duo_print (fun a => sz (hn a) (hw a)) (fun a => sz (hn a) (hw a)) hi hi))

def vector (op : WordOp) (hn : 0<n) (hw : 0<w) :=
  combo hn hw (arith op hn hw) (arith op hn hw)

theorem plus_run (hn : 0<n) (hw : 0<w) (x y : Block n w) :
    ComputesBits (vector .plus hn hw) (join (block x) (block y)) (block (x+y)) :=
  combo_run hn hw (arith_run .plus hn hw _ _) (arith_run .plus hn hw _ _)

theorem diff_run (hn : 0<n) (hw : 0<w) (x y : Block n w) :
    ComputesBits (vector .diff hn hw) (join (block x) (block y)) (block (x-y)) :=
  combo_run hn hw (arith_run .diff hn hw _ _) (arith_run .diff hn hw _ _)

theorem vector_print (op : WordOp) (hf : Fast f) (hg : Fast g) (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) :
    WordPrinted (fun a => vector op (hn a) (hw a)) :=
  combo_print hf hg hn hw (arith_print op hf hg hn hw) (arith_print op hf hg hn hw)

def mult (F : Family τ) (hn : 0<n) (hw : 0<w) : BinaryMap (size n w + size n w) (size n w) :=
  let R := BinaryMap.fst (sp hn hw) (span n w)
  let I := BinaryMap.snd (span n w) (sp hn hw)
  let J := fun A B => (F.low hn hw).comp (duo (sz hn hw) (sz hn hw) A B)
  ((arith .diff hn hw).comp ((J R R).pair (J I I))).pair
    ((arith .plus hn hw).comp ((J R I).pair (J I R)))

theorem mult_run (F : Family τ) (hn : 0<n) (hw : 0<w) (x y : Block n w) :
    ComputesBits (mult F hn hw) (join (block x) (block y)) (block (bmul x y)) := by
  have R := fun z : Block n w => ComputesBits.fst (sp hn hw) (table z.1) (table z.2)
  have I := fun z : Block n w => ComputesBits.snd (sp hn hw) (table z.1) (table z.2)
  have h := sz hn hw
  exact ((arith_run .diff hn hw _ _).comp
    (((F.run hn hw (x.1,y.1)).comp (duo_run h h (R x) (R y))).pair
      ((F.run hn hw (x.2,y.2)).comp (duo_run h h (I x) (I y))))).pair
    ((arith_run .plus hn hw _ _).comp
      (((F.run hn hw (x.1,y.2)).comp (duo_run h h (R x) (I y))).pair
        ((F.run hn hw (x.2,y.1)).comp (duo_run h h (I x) (R y)))))

theorem mult_print (F : Family τ) (hf : Fast f) (hg : Small g) (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) :
    WordPrinted (fun a => mult F (hn a) (hw a)) := by
  have hs := sf hf hg.binary
  have hc : WordPrinted (fun a => F.low (hn a) (hw a)) := ⟨nplus hs hs,hs,F.print hf hg hn hw⟩
  have R := WordPrinted.fst hs hs (fun a => sp (hn a) (hw a))
  have I := WordPrinted.snd hs hs (fun a => sp (hn a) (hw a))
  have h : ∀ a, 0 < size (f a) (g a) := fun a => sz (hn a) (hw a)
  exact ((arith_print .diff hf hg.binary hn hw).comp
    ((hc.comp (duo_print h h R R)).pair (hc.comp (duo_print h h I I)))).pair
    ((arith_print .plus hf hg.binary hn hw).comp
      ((hc.comp (duo_print h h R I)).pair (hc.comp (duo_print h h I R))))

end FourierSchur.MainHorner

end
end

-- Main Shear End Reference
section

/-! # Reference-stable estimate on the packed binary grids -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainShearEnd
open scoped ShearGatesPhysical

open Model NandCompiler Finset Matrix
open ShearGatesWords ShearGatesNumbers
open ShearGatesPhysical (Label identify relative)
open ShearGatesReference (Levels)
open ShearCells FiniteShears
open scoped Matrix.Norms.L2Operator

variable {n q p l : ℕ}

def index (n p q : ℕ) : Block n p × Label n q ≃ Bits (regSize n p q) :=
  (Equiv.prodCongr (Equiv.refl _) (identify n q).symm).trans (regs n p q)

def vector (v : Block n p → Label n q → ℂ) : Space (regSize n p q) :=
  WithLp.toLp 2 (fun i => v ((index n p q).symm i).1 ((index n p q).symm i).2)

theorem at_index (v : Block n p → Label n q → ℂ) (x : Block n p) (r : Label n q) :
    vector v (index n p q (x,r)) = v x r := by
  simp [vector]

theorem inverse_index (F : Block n p → Mat n) (x : Block n p) (r : Label n q) :
    (bitPerm F q).symm (index n p q (x,r)) =
      index n p q (x,(finitePermutation (2^q) (F x)).symm r) := by
  change (bitPerm F q).symm (reg (x,(identify n q).symm r)) = _
  rw [bitPerm_inverse]
  simp only [relative, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
  rfl

theorem vector_error (F : Block n p → Mat n) (v w : Block n p → Label n q → ℂ) :
    ‖quantum (bitPerm F q) (vector v) - vector w‖ ^ 2 =
      ∑ x, ∑ r, ‖v x ((finitePermutation (2^q) (F x)).symm r) - w x r‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,
    ← (index n p q).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun r _ => ?_
  change ‖vector v ((bitPerm F q).symm (index n p q (x,r))) -
    vector w (index n p q (x,r))‖ ^ 2 = _
  rw [inverse_index, at_index, at_index]

variable {R : Type*} [Fintype R]

def prepared (q : ℕ) (s : Finset (Levels n)) (α : R → Block n p → ℂ)
    (x : R → Block n p → Levels n → ℂ) (r : R) : Space (regSize n p q) :=
  vector (q:=q) fun h j => α r h * amplitude j (input s (x r h))

def transformed (q : ℕ) (s : Finset (Levels n)) (α : R → Block n p → ℂ)
    (x : R → Block n p → Levels n → ℂ) (U : Block n p → Mat n) (r : R) :
    Space (regSize n p q) :=
  vector (q:=q) fun h j => α r h * amplitude j (ideal (U h) s (x r h))

theorem reference (hq : 2 ≤ q)
    (F U : Block n p → Mat n)
    (s : Finset (Levels n)) (hl : ∀ u ∈ s, ∑ i, u i ≤ l)
    (α : R → Block n p → ℂ) (hα : ∑ r, ∑ h, ‖α r h‖ ^ 2 = 1)
    (x : R → Block n p → Levels n → ℂ)
    (hx : ∀ r h, α r h ≠ 0 → ∑ u ∈ s, ‖x r h u‖ ^ 2 = 1)
    (hu : ∀ r h, α r h ≠ 0 → U h ∈ unitaryGroup (Fin n) ℂ)
    (hf : ∀ r h, α r h ≠ 0 → ‖F h - U h‖ ≤ Grid.spacing (2^q) ^ 2) :
    ∑ r, ‖quantum (bitPerm F q) (prepared q s α x r) -
      transformed q s α x U r‖ ^ 2 ≤
        squaredBound n l (Grid.spacing (2^q)) := by
  let B := squaredBound n l (Grid.spacing (2^q))
  have he : Even (2^q:ℕ) := by
    rw [show q = (q-1)+1 by omega, pow_succ]
    exact ⟨_,mul_two _⟩
  have hn : 4 ≤ (2^q:ℕ) :=
    (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) hq)
  calc
    _ ≤ ∑ r, ∑ h, ‖α r h‖ ^ 2 * B := by
      refine sum_le_sum fun r _ => ?_
      rw [prepared, transformed, vector_error]
      refine sum_le_sum fun h _ => ?_
      simp only [← mul_sub, norm_mul, mul_pow, ← mul_sum]
      by_cases hz : α r h = 0
      · simp [hz]
      · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        simpa only [Fintype.card_fin] using
          supplied hn he (hu r h hz) (hf r h hz) s (x r h) (hx r h hz) l hl
    _ = _ := by simp only [← sum_mul, hα, one_mul, B]

end FourierSchur.MainShearEnd

end
end

-- Main Shear Layer TM
section

/-! # Binary generation of the register addresses of both passes -/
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

theorem addr_fast (hf : Fast f) (hg : Fast g) (hi : Fast l) (hj : Fast h) :
    Fast (fun q => addr (f q) (g q) (l q) (h q)) :=
  nplus (nprod hf (nplus (nprod hf hg) hi)) hj

theorem board_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => board (f q) (g q)) :=
  TMDiv.nat_div.comp ((TMDiv.nat_div.comp (hg.pair hf)).pair hf)

theorem row_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => row (f q) (g q)) :=
  TMDiv.nat_mod.comp ((TMDiv.nat_div.comp (hg.pair hf)).pair hf)

theorem col_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => col (f q) (g q)) := TMDiv.nat_mod.comp (hg.pair hf)

theorem branch_fast (hR : 0<R) (a : Fin R → ZMat v) (hf : Fast f) (hg : Fast g) :
    RowsFast (fun q => branch hR a (f q) (g q)) := by
  constructor
  · intro u
    exact dispatch (x:=fun q => clip hR (board (f q) (g q)))
      (clip_fast (fast_const R) (board_fast hf hg) (fun _ => hR))
      (fun r _ => a r u.1 u.2) (fun _ => fast_const _)
  · intro u
    exact addr_fast (nprod hf (fast_const v))
      (TMDiv.nat_div.comp ((board_fast hf hg).pair (fast_const R)))
      (nplus (row_fast hf hg) (nprod hf (fast_const u.1.val)))
      (nplus (col_fast hf hg) (nprod hf (fast_const u.2.val)))

theorem collect_fast (hv : 0<v) (c : Fin R → ZMat v) (hf : Fast f) (hg : Fast g) :
    RowsFast (fun q => collect hv c (f q) (g q)) := by
  have hn := nprod hf (fast_const v)
  have hr := row_fast hn hg
  have hc := col_fast hn hg
  constructor
  · intro r
    let x := fun q => clip hv (row (f q*v) (g q)/f q)
    let y := fun q => clip hv (col (f q*v) (g q)/f q)
    refine dispatch (x:=x)
      (clip_fast (fast_const v) (TMDiv.nat_div.comp (hr.pair hf)) (fun _ => hv))
      (fun i q => c r i (y q)) (fun i => ?_)
    exact dispatch (x:=y)
      (clip_fast (fast_const v) (TMDiv.nat_div.comp (hc.pair hf)) (fun _ => hv))
      (fun j _ => c r i j) (fun _ => fast_const _)
  · intro r
    exact addr_fast hf
      (nplus (nprod (fast_const R) (board_fast hn hg)) (fast_const r.val))
      (TMDiv.nat_mod.comp (hr.pair hf)) (TMDiv.nat_mod.comp (hc.pair hf))

theorem small_le (hf : Fast f) (hg : Small g) (hh : ∀ q, f q ≤ g q) : Small f := by
  obtain ⟨P,hP⟩ := hg.bound
  exact EffectiveLibraryArithmetic.decode (EffectiveLibraryInteger.unsigned_iff.mpr hf)
    P (fun q => (hh q).trans (hP q))

def down (hR : 0<R) (a : Fin R → ZMat v) (k t : ℕ) :=
  branch hR a (v^(k-(t+1)))

def up (hv : 0<v) (c : Fin R → ZMat v) (k t : ℕ) :=
  collect hv c (v^(min t k))

theorem down_fast (hR : 0<R) (a : Fin R → ZMat v) (hl : Small l) (hf : Fast f) (hg : Fast g) :
    RowsFast (fun q => down hR a (l q) (f q) (g q)) :=
  branch_fast hR a (power_fast (fast_const v)
    (small_le (nat_sub.comp (hl.binary.pair (nplus hf (fast_const 1))))
      hl (fun _ => Nat.sub_le ..))) hg

theorem up_fast (hv : 0<v) (c : Fin R → ZMat v) (hl : Small l) (hf : Fast f) (hg : Fast g) :
    RowsFast (fun q => up hv c (l q) (f q) (g q)) :=
  collect_fast hv c (power_fast (fast_const v)
    (small_le (min_binary hf hl.binary) hl (fun _ => min_le_right ..))) hg

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Elementary Args
section

/-! # Assembly of either shifted or unshifted evaluation input from a packed context -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (join)
open BitCircuit (code)
open CBuildFixed (p Word evalInput)
open CBuildLists (Context)
open CBuildPower (evalArgs evalZero bottom offset units)
open CFourSlots (Code)
open CFourCoeff (Deg)
open ElementaryFixed (ofNatWord)
open ElementarySize (IsPolynomial const)
open PositiveFixed
open SchurCode (pack)
open scoped Classical
variable {L : ℕ} {L' : ℕ → ℕ} {u' c' b' : ℕ → Bool}
variable {s' : ∀ q, Code (L' q)} {a' : ∀ q, Deg (L' q)}

namespace PositiveArgs

def delta (L : ℕ) (shift c b : Bool) : Word L :=
  if shift then CBuildPower.offset L c b else 0

def gapMap (L : ℕ) (shift c b : Bool) (s : Code L) :
    BinaryMap (positiveContextWidth L) (widthOf L) :=
  let z := constant (positiveContextWidth L) L (delta L shift c b)
  let t := (positiveLift (PS.tick L) L).comp (tick L b)
  (subMap L).comp (((addMap L).comp (t.pair z)).pair (lowerMap L b s))

theorem gapMap_run (x : Context L) (shift c b : Bool) (s : Code L) :
    ComputesBits (gapMap L shift c b s) (positiveContextBits x)
      (code (ofNatWord (p L) (x b).1.1.1 + delta L shift c b - bottom L s (x b).1)) :=
  (subMap_run _ _).comp (((addMap_run _ _).comp
    (((positiveLift_run L _).comp (tick_run x b)).pair (constant_run _ _))).pair
      (lowerMap_run x b s))

theorem gapMap_print (hL : Small L') (hu : Fast u') (hc : Fast c') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    WordPrinted (fun q => gapMap (L' q) (u' q) (c' q) (b' q) (s' q)) := by
  have hd : Fast (fun q => (delta (L' q) (u' q) (c' q) (b' q)).toNat) := by
    simp only [delta,apply_ite BitVec.toNat]
    exact hu.branch (offset_fast hL hc hb) (fast_const 0)
  have hz := constant_print (X:=fun q => delta (L' q) (u' q) (c' q) (b' q))
    (PS.context_fast hL.binary) hL hd
  have ht := (lift_print (PS.tick_fast hL.binary) hL).comp (tick_print hL.binary hb)
  exact (subMap_print hL).comp (((addMap_print hL).comp (ht.pair hz)).pair
    (lowerMap_print hL hb hs))

def gapFee (L : ℕ) := (2+2+(addMap L).count)+lowerFee L+(subMap L).count

theorem gapMap_count (L : ℕ) (shift c b : Bool) (s : Code L) :
    (gapMap L shift c b s).count = gapFee L := by
  change ((tick L b).count+2+2+(addMap L).count)+(lowerMap L b s).count+(subMap L).count = _
  rw [lowerMap_count]
  cases b <;> rfl

theorem gapFee_cost : IsPolynomial gapFee :=
  (((const (2+2)).add addMap_cost).add lowerFee_cost).add subMap_cost

end PositiveArgs

open PositiveArgs (lowerMap gapMap unitsMap lowerFee gapFee unitFee)

def positiveEvalArgs (L : ℕ) (shift c b : Bool) (s : Code L) :
    BinaryMap (positiveContextWidth L) (evalWidth L) :=
  (lowerMap L b s).pair ((PositiveArgs.gapMap L shift c b s).pair (unitsMap L b s))

theorem positiveEvalArgs_run (L : ℕ) (shift c b : Bool) (s : Code L) (x : Context L) :
    ComputesBits (positiveEvalArgs L shift c b s) (positiveContextBits x)
      (evalBits (if shift then evalArgs L c b s (x b).1 else evalZero L b s (x b).1)) := by
  have h := (PositiveArgs.lowerMap_run x b s).pair
    ((PositiveArgs.gapMap_run x shift c b s).pair (PositiveArgs.unitsMap_run x b s))
  cases shift <;> exact h

theorem positiveEvalArgs_print (hL : Small L') (hu : Fast u') (hc : Fast c') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    WordPrinted (fun q => positiveEvalArgs (L' q) (u' q) (c' q) (b' q) (s' q)) :=
  (PositiveArgs.lowerMap_print hL hb hs).pair
    ((PositiveArgs.gapMap_print hL hu hc hb hs).pair (PositiveArgs.unitsMap_print hL hb hs))

def positiveEvalArgsFee (L : ℕ) := lowerFee L + (PositiveArgs.gapFee L + unitFee L * positiveDegrees L)

theorem positiveEvalArgs_count (L : ℕ) (shift c b : Bool) (s : Code L) :
    (positiveEvalArgs L shift c b s).count = positiveEvalArgsFee L := by
  change (lowerMap L b s).count + ((PositiveArgs.gapMap L shift c b s).count + (unitsMap L b s).count) = _
  rw [PositiveArgs.lowerMap_count,PositiveArgs.gapMap_count,PositiveArgs.unitsMap_count]
  rfl

theorem positiveEvalArgs_cost : IsPolynomial positiveEvalArgsFee :=
  PositiveArgs.lowerFee_cost.add (PositiveArgs.gapFee_cost.add PositiveArgs.unitsMap_cost)

theorem positiveEvalArgsFee_fast (hL : Small L') :
    Fast (fun q => positiveEvalArgsFee (L' q)) := by
  have hs : Fast (fun q => (positiveIndex (L:=L' q) none).val) :=
    nprod (nplus hL.binary (fast_const 1)) (fast_const 3)
  have he := (positiveEvalArgs_print (s':=fun _ => none) hL
    (fast_const false) (fast_const false) (fast_const false) hs).printed.count
  simpa only [positiveEvalArgs_count] using he

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Merge
section

/-! # Merging a live source slot into an accumulating target register -/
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

def live (L : ℕ) := BinaryMap.fst (Nat.succ_pos 0) (positiveSiteWidth L)
def info (L : ℕ) := BinaryMap.snd 1 (site_pos L)
def readTick (L : ℕ) := BinaryMap.fst (tick_pos L) (powers L)
def readPowers (L : ℕ) := BinaryMap.snd (tick L) (powers_pos L)

theorem live_run (z : PositiveSlot L) :
    ComputesBits (live L) (positiveSlotBits z) (positiveBool z.1) :=
  ComputesBits.fst _ _ _
theorem info_run (z : PositiveSlot L) :
    ComputesBits (info L) (positiveSlotBits z) (positiveSiteBits z.2) :=
  ComputesBits.snd _ _ _
theorem readTick_run (z : SiteInfo L) :
    ComputesBits (readTick L) (positiveSiteBits z) (code z.1) :=
  ComputesBits.fst _ _ _
theorem readPowers_run (z : SiteInfo L) :
    ComputesBits (readPowers L) (positiveSiteBits z) (powBits z.2) :=
  ComputesBits.snd _ _ _

def mergeNew (L : ℕ) :=
  let x := (info L).comp (BinaryMap.fst (slot_pos L) (positiveSlotWidth L))
  let y := (info L).comp (BinaryMap.snd (positiveSlotWidth L) (slot_pos L))
  (positiveFlag (positiveSlotWidth L + positiveSlotWidth L) true).pair
    (((readTick L).comp x).pair ((plusAll L).comp
      (((readPowers L).comp y).pair ((readPowers L).comp x))))

theorem mergeNew_run (x y : PositiveSlot L) :
    ComputesBits (mergeNew L) (join (positiveSlotBits x) (positiveSlotBits y))
      (positiveSlotBits (positiveMerge true x y)) := by
  have hx := (info_run x).comp (ComputesBits.fst (slot_pos L) (positiveSlotBits x) (positiveSlotBits y))
  have hy := (info_run y).comp (ComputesBits.snd (slot_pos L) (positiveSlotBits x) (positiveSlotBits y))
  exact (positiveFlag_run _ true).pair (((readTick_run x.2).comp hx).pair
    ((plusAll_run y.2.2 x.2.2).comp (((readPowers_run y.2).comp hy).pair ((readPowers_run x.2).comp hx))))

def merge (L : ℕ) :=
  let s := positiveSlotWidth L
  let p := BinaryMap.snd 1 (Nat.add_pos_left (slot_pos L) s)
  positiveChoose (BinaryMap.fst (Nat.succ_pos 0) (s+s))
    ((mergeNew L).comp p) ((BinaryMap.snd s (slot_pos L)).comp p)

theorem merge_run (b : Bool) (x y : PositiveSlot L) :
    ComputesBits (merge L) (join (positiveBool b) (join (positiveSlotBits x) (positiveSlotBits y)))
      (positiveSlotBits (positiveMerge b x y)) := by
  let Z := join (positiveSlotBits x) (positiveSlotBits y)
  have hp := ComputesBits.snd (Nat.add_pos_left (slot_pos L) _) (positiveBool b) Z
  have he := positiveChoose_run (ComputesBits.fst (Nat.succ_pos 0) (positiveBool b) Z)
    ((mergeNew_run x y).comp hp)
    ((ComputesBits.snd (slot_pos L) (positiveSlotBits x) (positiveSlotBits y)).comp hp)
  cases b <;> exact he

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Operation Bound
section

/-! # Dimension-dependent precision, division and determinant estimates -/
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

theorem pmP_bound (hr : PMCharge q r 1 1) (hw : PMCharge q w 1 1) :
    PMCharge q (pmP r w) 36 2 := by
  simp only [pmP,CTwoRoundWords.bits,Fintype.card_fin]
  have hp := hr.pos
  have hu := ((hw.mulNum 2).add (num hp 4)).add (num hp 4)
  exact ((hr.add (num hp 1)).mul ((hu.add (hr.mulNum 2)).add (num hp 5))).add (num hp 2)

theorem pmV_bound (hr : PMCharge q r 1 1) (hw : PMCharge q w 1 1) :
    PMCharge q (pmV r w) 59 2 := by
  have ht := pmP_bound hr hw
  simp only [pmV,CTwoRoundWords.size,pmP,CTwoRoundWords.bits,Fintype.card_fin] at ht ⊢
  have hp := hr.pos
  have hu := ((hw.mulNum 2).add (num hp 4)).mulNum 2
  exact (((ht.add hu).add (hr.mulNum 2)).add hw).add (num hp 8)

theorem pmDiv_bound (hw : PMCharge q w 59 2) (hp : PMCharge q p 13 1) :
    PMCharge q (pmDivFee w p) 169299949 6 := by
  have ht := hw.pos
  have hd := (hw.add hp).add (num ht 1)
  have hs := (hw.mulNum 2).add (num ht 2)
  have hv := ((hw.mulNum 2).add (hp.mulNum 2)).add (num ht 4)
  have hx := (hv.add (hd.mulNum 2)).add (num ht 3)
  have hr := hx.prod.add (hx.prod.add hx.slt)
  have ha := (hd.sum.add (hr.add (hd.mulNum 4))).mul hd
  exact (hs.prod.add hs.slt).add (hv.prod.add (hv.prod.add (hv.prod.add ha)))

theorem pmDet_bound (hr : PMCharge q r 1 1) (hw : PMCharge q w 36 2) :
    PMCharge q (pmDetFee r w) 106104 8 := by
  have hn := arg hr.pos ((Nat.sub_le r 1).trans (show r≤q by simpa using hr.le))
  have hh := (hw.prod.add hw.sum).mul hr
  have hm := (hh.mul hr).mul hr
  have hu := ((hw.prod.add hw.diff).mul hr).mul hr
  have hs := (hw.prod.mul hr).mul hr
  exact ((hm.add (hh.add hu)).mul hn).add (hs.add (hm.add hh))

theorem pmInverse_bound (hr : PMCharge q r 1 1) (hw : PMCharge q w 1 1) :
    PMCharge q (pmIFee r w) 106488 8 := by
  have hu := ((hw.mulNum 2).add (num hr.pos 4)).add (num hr.pos 4)
  have hd := (hu.diff.mul hr).mul hr
  exact hd.add (hd.add (pmDet_bound hr (pmP_bound hr hw)))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Exam
section

/-! # The single Boolean test used for the positive one-column phase oracle -/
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

inductive RfExam where
  | probe | prior | count | base | register | trial | limit | coin

def rfExamInputs (V : ℕ → ℕ) (n a b p i j t : ℕ) (f : Bool) :
    RfExam → BitVec (rfWidth a b p)
  | .probe => BitVec.ofNat _ (V i)
  | .prior => BitVec.ofNat _ (rfAcc V (V i) b n)
  | .count => BitVec.ofNat _ (rfCount V n)
  | .base => BitVec.ofNat _ (2^b)
  | .register => BitVec.ofNat _ j
  | .trial => BitVec.ofNat _ t
  | .limit => BitVec.ofNat _ (2^p)
  | .coin => BitVec.ofNat _ (if f then 1 else 0)

def rfTestNum : WordExpr RfExam :=
  ePick (eEq (.var .probe) 0) 0 (.var .prior)
def rfTestDen : WordExpr RfExam := .var .count * .var .base
def rfAccept : WordExpr RfExam :=
  eAnd (eLess 0 rfTestDen)
    (eLess ((WordExpr.var .trial * .var .trial) * rfTestDen)
      ((WordExpr.var .limit * .var .limit) * rfTestNum))
def rfFlag : WordExpr RfExam :=
  eAnd (.var .coin) (eNot (eAnd (eEq (.var .register) 0) rfAccept))

def rfAccepted (V : ℕ → ℕ) (n b p i j t : ℕ) :=
  j=0 ∧ radicalTest (rfNum V n (V i) b) (rfDen V n b) (2^p) t

def rfBit (V : ℕ → ℕ) (n b p i j t : ℕ) (f : Bool) :=
  if rfAccepted V n b p i j t then false else f

theorem rfExam_size (hv : StripColumn n a V) (i b : ℕ) :
    rfNum V n (V i) b ≤ 2^(rfSpan a b*1) ∧
    rfDen V n b ≤ 2^(rfSpan a b*1) := by
  rw [Nat.mul_one]
  have h := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (rfSpan_cap hv.fits b)
  constructor
  · rw [rfNum]
    split
    · exact Nat.zero_le _
    exact (rfAcc_bound hv.toStripTape _ _ le_rfl).trans h
  rw [rfDen,mul_comm]
  exact (Nat.mul_le_mul_left _ ((rfCount_bound V n).trans (by omega))).trans h

theorem rfExam_num (hv : StripColumn n a V) (i b p j t : ℕ) (f : Bool) :
    ExprVal (rfExamInputs V n a b p i j t f) rfTestNum (rfNum V n (V i) b) := by
  let U := rfExamInputs V n a b p i j t f
  have h : ExprVal U (.var .probe) (V i:ℤ) := (BitVec.ofInt_natCast _ _).symm
  have hr : ExprVal U (.var .prior) (rfAcc V (V i) b n:ℤ) := (BitVec.ofInt_natCast _ _).symm
  have hw := rfWidth_fit hv.fits b p
  have hx := (hv.small_any i).trans_lt ((Nat.lt_succ_self _).trans hw.short)
  have he := eChoose (eNat_eq (J:=0) (by have := hw.size;omega) h (eZero U) hx
    (by positivity)) (eZero U) hr
  unfold rfTestNum rfNum
  convert he using 1
  split <;> simp

theorem rfExam_den (V : ℕ → ℕ) (n a b p i j t : ℕ) (f : Bool) :
    ExprVal (rfExamInputs V n a b p i j t f) rfTestDen (rfDen V n b) := by
  let U := rfExamInputs V n a b p i j t f
  have h : ExprVal U (.var .count) (rfCount V n:ℤ) := (BitVec.ofInt_natCast _ _).symm
  have hr : ExprVal U (.var .base) ((2^b:ℕ):ℤ) := (BitVec.ofInt_natCast _ _).symm
  rw [rfDen,Nat.cast_mul]
  exact eMul h hr

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coin Circuit
section

/-! # Generated sampling circuit and constant-pass amplitude amplification -/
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

theorem pcPortWidth_fast (hw : Fast W) (hp : Fast P) :
    Fast (fun z => pcPortWidth (W z) (P z)) :=
  nplus (nplus hw (fast_const 1)) (nplus hp (fast_const 1))

theorem pcPorts_fast (hw : Fast W) (hp : Fast P) (r : FisherArg) :
    TableBits (fun z => pcPorts (W z) (P z) r) := by
  have hz := pcPortWidth_fast hw hp
  have hy := nplus hw (fast_const 1)
  intro j hj
  cases r with
  | limit => exact zeroHigh_fast hz hw (fun {_} hi => nplus (fast_const 0) hi) hj
  | mask => exact powerWord_fast hz (nat_sub.comp (hw.pair (fast_const 1))) hj
  | choice => exact zeroHigh_fast hz (fast_const 1) (fun {_} hi => nplus hw hi) hj
  | sample => exact zeroHigh_fast hz hp (fun {_} hi => nplus hy hi) hj
  | range => exact powerWord_fast hz hp hj
  | coin => exact zeroHigh_fast hz (fast_const 1) (fun {_} hi => nplus (nplus hy hp) hi) hj

theorem pcRows_fast (hw : Fast W) (hp : Fast P) :
    TableRows (fun z => (pcMap (W z) (P z)).rows) := by
  have hz := pcPortWidth_fast hw hp
  intro j hj
  exact concat_fast (fast_const 2) firstPair_fast
    (exprRows_fast pcExpr (nplus hz (fast_const 2)) hz (fisherBits_fast hw hp)
      (pcPorts_fast hw hp)) hj

theorem pcMap_print (hw : Fast W) (hp : Fast P) :
    BinaryPrinted (fun z => pcMap (W z) (P z)) := by
  have hz := pcPortWidth_fast hw hp
  have ht := fisherBits_fast hw hp
  refine ⟨nplus (fast_const 2) (exprFee_fast pcExpr ht),?_,?_⟩
  · exact pcRows_fast (hw.comp TMPair.unpair.fst) (hp.comp TMPair.unpair.fst)
  intro i _
  exact (exprPort_fast pcExpr (nplus hz (fast_const 2)) hz ht
    (pcPorts_fast hw hp) (fast_const 0)).comp TMPair.unpair.fst

abbrev pcRoom (w p : ℕ) := kickRoom (pcMap w p)
theorem pcDataFit (w p : ℕ) : w+1 < pcRoom w p :=
  (show w+1 < pcPortWidth w p by unfold pcPortWidth;omega).trans_le
    (Nat.le_add_right _ _)

theorem pcSrcFit (w p : ℕ) : w < pcRoom w p :=
  (Nat.le_add_right _ _).trans_lt (pcDataFit w p)

def pcDraw (w p : ℕ) : Circuit (pcRoom w p) :=
  widen (Nat.le_add_right _ _) (carry (w+1) (BinaryQFT.transform (p+1)))

def pcWave (w p : ℕ) : Circuit (pcRoom w p) :=
  widen (pcDataFit w p).le (carry w (BinaryQFT.transform 1)) ++
    pcDraw w p ++ kick (pcMap w p) ++ dagger (pcDraw w p)

abbrev pcWidth (w p : ℕ) := pcRoom w p + (1+fisherWork (pcRoom w p))

def pcScale (w p : ℕ) : Circuit (pcWidth w p) :=
  boost (pcWave w p) (fisherMirror (pcDataFit w p)) (fisherMirror (pcSrcFit w p)) 1

abbrev positiveCoinWidth (w p : ℕ) := pcWidth w (p+4)
def positiveCoin (w p : ℕ) : Circuit (positiveCoinWidth w p) := pcScale w (p+4)

theorem positiveCoin_fit (w p : ℕ) : w+1 ≤ positiveCoinWidth w p :=
  (pcDataFit _ _).le.trans (Nat.le_add_right _ _)

theorem pcRoom_fast (hw : Fast W) (hp : Fast P) :
    Fast (fun z => pcRoom (W z) (P z)) :=
  kickRoom_fast (pcPortWidth_fast hw hp) (pcMap_print hw hp)

theorem pcWidth_fast (hw : Fast W) (hp : Fast P) :
    Fast (fun z => pcWidth (W z) (P z)) :=
  nplus (pcRoom_fast hw hp) (nplus (fast_const 1) (fisherWork_fast (pcRoom_fast hw hp)))

theorem positiveCoinWidth_fast (hw : Fast W) (hp : Fast P) :
    Fast (fun z => positiveCoinWidth (W z) (P z)) :=
  pcWidth_fast hw (nplus hp (fast_const 4))

theorem pcScale_print (hw : Fast W) (hp : Fast P) :
    Uniform parameters (fun z => pcWidth (W z) (P z)) (fun z => pcScale (W z) (P z)) := by
  have ht := pcRoom_fast hw hp
  have ha := nplus hw (fast_const 1)
  have hu := widen_uniform (carry_uniform (uniform_reindex uniform_binary (fast_const 1)) hw)
    ht (fun _ => (pcDataFit _ _).le)
  have hd := widen_uniform (carry_uniform
    (uniform_reindex uniform_binary (nplus hp (fast_const 1))) ha) ht
      (fun _ => Nat.le_add_right _ _)
  have hk := kick_print (pcPortWidth_fast hw hp) (pcMap_print hw hp)
  have hs := TMAdjoint.uniform_append (TMAdjoint.uniform_append (TMAdjoint.uniform_append hu hd)
    hk) (TMAdjoint.uniform_dagger hd)
  exact uniform_boost ht (fisherWork_fast ht) hs
    (fisherMirror_print ha ht (fun _ => pcDataFit _ _))
    (fisherMirror_print hw ht (fun _ => pcSrcFit _ _))
    (fast_const 1) (fun _ => le_rfl)

theorem positiveCoin_print (hw : Fast W) (hp : Fast P) :
    Uniform parameters (fun z => positiveCoinWidth (W z) (P z))
      (fun z => positiveCoin (W z) (P z)) :=
  pcScale_print hw (nplus hp (fast_const 4))

end FourierSchur.SmallUniform

end
end

-- Main Dag Route
section

/-! Offset addressing admits empty input fields. The exponent is passed directly to the power block. -/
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

variable {F : BinaryMap n m} {f : ∀ q, BinaryMap (N q) (M q)}
variable {x : Bits n} {y : Bits m} {z : Bits k}

def embed (F : BinaryMap n m) (i : ℕ) (h : i+n ≤ k) : BinaryMap k m :=
  let a := fun j => i+j
  let ha : Accepts k n a := fun _ hj => (Nat.add_lt_add_left hj i).trans_le h
  ⟨F.count,F.pushRows k a,F.pushOut k a,F.pos,F.push_safe ha,F.push_ready ha⟩

theorem embed_run (hf : ComputesBits F x y) (h : i+n ≤ k)
    (hz : ∀ v, AtBits v 0 z → AtBits v i x) :
    ComputesBits (embed F i h) z y :=
  fun v hv hr => BinaryMap.push_run hf (reads_at (hz v hv)) hr

theorem embed_print (hf : WordPrinted f) (hk : Fast K) (hi : Fast J) (h : ∀ q, J q+N q≤K q) :
    WordPrinted (fun q => embed (f q) (J q) (h q)) := by
  have hu := TMPair.unpair.fst
  have ha : TableBits (fun q : ℕ => fun i => J q.unpair.1 + i) :=
    fun {_} hj => nplus (hi.comp hu) hj
  exact ⟨hk,hf.output,hf.printed.count,
    BinaryMap.pushRows_fast (hf.input.comp hu) (hk.comp hu) ha hf.printed.rows,
    BinaryMap.pushOut_fast (hf.input.comp hu) (hk.comp hu) ha hf.printed.ports⟩

def appendField (F : BinaryMap n m) (i : ℕ) (h : i+b ≤ n) : BinaryMap n (m+b) where
  count := F.count
  rows := F.rows
  out := joinAt m F.out (fun j => i+j)
  pos := Nat.add_pos_left F.pos b
  safe := F.safe
  ready := join_safe F.ready ((seq_at i b).weaken (h.trans (Nat.le_add_right ..)))

theorem appendField_run (hf : ComputesBits F x y) (h : i+k ≤ n)
    (hz : ∀ v, AtBits v 0 x → AtBits v i z) :
    ComputesBits (appendField F i h) x (join y z) :=
  fun v hv hr => (hf v hv hr).joined (reads_at (hz v hv))

theorem appendField_print (hf : WordPrinted f) (hb : Fast B) (hi : Fast J)
    (h : ∀ q, J q+B q≤N q) :
    WordPrinted (fun q => appendField (f q) (J q) (h q)) := by
  have hu := TMPair.unpair.fst
  have ha : TableBits (fun q : ℕ => fun i => J q.unpair.1 + i) :=
    fun {_} hj => nplus (hi.comp hu) hj
  exact ⟨hf.input,nplus hf.output hb,hf.printed.count,hf.printed.rows,
    joinAt_fast (hf.output.comp hu) hf.printed.ports ha⟩

def identity (hn : 0<n) := BinaryMap.wiring hn id (n:=n) (fun _ h => h)

theorem identity_run (hn : 0<n) (x : Bits n) :
    ComputesBits (identity hn) x x :=
  ComputesBits.wiring hn _ (fun _ => rfl)

theorem identity_print (hn : Fast N) (h : ∀ i, 0<N i) :
    WordPrinted (fun q => identity (h q)) :=
  ⟨hn,hn,fast_const 0,firstPair_fast,fun {_} hi => hi⟩

end MainDag

end FourierSchur.SmallUniform

end
end

-- Main Horner Constants
section

/-! # Uniform diagonal coefficients for the rounded Horner recursion -/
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

def diagonal (hn : 0<n) (hw : 0<w) (m : ℕ) (a : ℤ) : BinaryMap m (size n w) :=
  (fill hn hw m (fun i j => if i.val = j.val then a.toNat else 0)).pair
    (fill hn hw m (fun _ _ => 0))

theorem diagonal_run (hn : 0<n) (hw : 0<w) (x : Bits m) (a : ℤ) (ha : 0≤a) :
    ComputesBits (diagonal hn hw m a) x (block (pack w (constant n a))) := by
  have hr : (pack w (constant n a)).1 = fun i j =>
      BitVec.ofNat w (if i.val = j.val then a.toNat else 0) := by
    funext i j
    change BitVec.ofInt w ((a • (1 : Rank.ZMat n)) i j) = _
    by_cases hij : i=j
    · subst j
      rw [← BitVec.ofInt_natCast]
      simp [Int.toNat_of_nonneg ha]
    · rw [← BitVec.ofInt_natCast]
      simp [hij,show i.val ≠ j.val from mt Fin.ext hij]
  have hi : (pack w (constant n a)).2 = fun _ _ => BitVec.ofNat w 0 := by
    funext i j
    change BitVec.ofInt w 0 = _
    simp
  rw [block,hr,hi]
  exact (fill_run hn hw x _).pair (fill_run hn hw x _)

theorem diagonal_print (hf : Fast f) (hg : Fast g) (hh : Fast h) (hn : ∀ a, 0<f a)
    (hw : ∀ a, 0<g a) {y : ℕ → ℤ} (hy : Fast y) :
    WordPrinted (fun a => diagonal (hn a) (hw a) (h a) (y a)) := by
  have ht : Fast (fun a => (y a).toNat) := by
    have he (a : ℤ) : a.toNat = EffectiveLibraryBinary.posPart a := by
      unfold EffectiveLibraryBinary.posPart; split <;> omega
    simp only [he]
    exact EffectiveLibraryBinary.positive.comp hy
  apply WordPrinted.pair
  · apply fill_print hf hg hh
    intro a i j ha hi hj
    exact A2TM.choose (nat_eq.comp (hi.pair hj)) (ht.comp ha) (fast_const 0)
  · apply fill_print hf hg hh
    exact fun _ _ _ => fast_const 0

def coef (κ d i : ℕ) := A2TMHorner.word κ d (depth κ - (i+1))

theorem coef_nonneg (κ d i : ℕ) : 0 ≤ coef κ d i := by
  unfold coef A2TMHorner.word coeff
  apply mul_nonneg _ (by positivity)
  rw [round_eq]
  apply Int.floor_nonneg.mpr
  positivity

theorem coef_fast (hκ : Small f) (hd : Small g) (hi : Fast h) :
    Fast (fun a => coef (f a) (g a) (h a)) := by
  have hm := A2TMHorner.depth_small hκ
  have hj := PositiveFixed.bounded_small
    (nat_sub.comp (hm.binary.pair (nplus hi (fast_const 1)))) hm (fun _ => Nat.sub_le ..)
  have hu := hd.mul (hm.sub hj)
  have hpow := (Exact.two.pow hu).floor
  simp only [show ∀ n : ℕ, ⌊(2:ℝ)^n⌋ = (2:ℤ)^n by
    intro n; rw [← Int.floor_intCast (R:=ℝ) ((2:ℤ)^n)]; norm_cast] at hpow
  exact EffectiveLibraryBinary.int_mul.comp ((A2TMHorner.coefficients hκ hj).pair hpow)

def minus (hn : 0<n) (hw : 0<w) : BinaryMap (span n w) (span n w) :=
  (arith .diff hn hw).comp ((fill hn hw _ (fun _ _ => 0)).pair (positiveId (sp hn hw)))

theorem minus_run (hn : 0<n) (hw : 0<w) (x : Words n w) :
    ComputesBits (minus hn hw) (table x) (table (-x)) := by
  rw [← zero_sub x]
  exact (arith_run .diff hn hw 0 x).comp
    ((fill_run hn hw _ (fun _ _ => 0)).pair (positiveId_run (sp hn hw) _))

theorem minus_print (hf : Fast f) (hg : Fast g) (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) :
    WordPrinted (fun a => minus (hn a) (hw a)) := by
  apply (arith_print .diff hf hg hn hw).comp
  apply WordPrinted.pair
  · apply fill_print hf hg (sf hf hg)
    exact fun _ _ _ => fast_const 0
  · exact ⟨sf hf hg,sf hf hg,positiveId_print (fun a => sp (hn a) (hw a))⟩

def imaginary (hn : 0<n) (hp : 0<p) (hw : 0<w) : BinaryMap (size n p) (size n w) :=
  let A := extend hn hp hw
  ((minus hn hw).comp (A.comp (BinaryMap.snd _ (sp hn hp)))).pair
    (A.comp (BinaryMap.fst (sp hn hp) _))

theorem imaginary_run (hn : 0<n) (hp : 0<p) (hw : 0<w) (x : Block n p) :
    ComputesBits (imaginary hn hp hw) (block x) (block (pack w (timesI (read x)))) := by
  have he : pack w (timesI (read x)) =
      (-(ShearGatesWords.widen w x).2,(ShearGatesWords.widen w x).1) := by
    apply Prod.ext
    · funext i j; exact BitVec.ofInt_neg
    · rfl
  rw [he]
  exact ((minus_run hn hw _).comp ((extend_run hn hp hw x.2).comp
    (ComputesBits.snd (sp hn hp) _ _))).pair
    ((extend_run hn hp hw x.1).comp (ComputesBits.fst (sp hn hp) _ _))

theorem imaginary_print (hf : Fast f) (hp : Fast h) (hw : Fast g)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<h a) (h₂ : ∀ a, 0<g a) :
    WordPrinted (fun a => imaginary (hn a) (h₁ a) (h₂ a)) := by
  have hs := sf hf hp
  have ha := extend_print hf hp hw hn h₁ h₂
  exact ((minus_print hf hw hn h₂).comp
    (ha.comp (WordPrinted.snd hs hs (fun a => sp (hn a) (h₁ a))))).pair
    (ha.comp (WordPrinted.fst hs hs (fun a => sp (hn a) (h₁ a))))

end FourierSchur.MainHorner

end
end
