import FourierSchur.Recursion.RecursiveTransformResources

-- Recursive Compiler Splice Entry
section

/-! The full-height inverse and its adjoint on all valid Fourier packets, with the same occurrence ledger. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Splice
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_width chain_length)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open QueryPhysical (Library)
open RowExtension (Paid)
open Ledger (serial)
open Direct (Enc)
open InitLaunch (Domain)
open RowHalvingScale (Input)
open PermutationNetwork (job)
open SignedTransposition (steps tableaux images)
open Permutation (device total start)
open MainPhysical (Ordered access joinBank)
variable {L M r w d A i m N n K e t J j k X Y Z : ℕ} {H δ ε a B : ℝ}
variable {U T V : Machine} {lib : Library} {table : ℕ → ℕ → ℕ → Library}
open Strict.UniformStop (bothWays dual)
open RecursionNode (Site convertPair)
open SignedTransposition (exchanged exchanged_fast exchanged_job)
open RowRecursionChild (cap)
variable {E : Cell} {s u : ℕ}

def close (T : Machine) (q : ℕ) (E : Cell) := terminal E (Permutation.device T q)

theorem close_print (ht : Printed T) (hu : Printed U) :
    Printed (fun q => close T q (U q)) := by
  have hf := Permutation.device_print ht
  have hr : Printed (fun q => directed (Permutation.device T q) true) :=
    ⟨hf.1,hf.2.2,TMAdjoint.uniform_dagger hf.2.2⟩
  exact chain_printed hu hr

theorem closing (ht : Printed T) (ho : Ordered V T t K e) (h : access V table t K)
    (ha : 0<a) (hB : 0≤B) (hx : ((M*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hL : start K ⌈a⌉₊ B ≤ L) (x : Input L M M w) (i : ℕ)
    (he : Enc E M M w (by have := (RowHalvingScale.data x).2.2.1;omega) δ)
    (hp : Paid (joinBank table (L^2)) E.2 J X (peak L M w e)) :
    let z := close T (job L M M w ⌈a⌉₊ i) E
    (∃ hw : RectRegisters.W M ≤ z.1,
      Direct.Explicit.Restricted.Action (F:=directed z true) w hw (δ+gap a L)) ∧
    bothWays (joinBank table (L^2)) z (J+portFee L M M w e)
      (X+M*L^(2*(e+8))) (peak L M w e) := by
  obtain ⟨f,p⟩ := site_port ht ho h ha hB hx hL x le_rfl i
  let u := Permutation.device T (job L M M w ⌈a⌉₊ i)
  exact ⟨terminal_action (p:=E) (u:=u) (RowHalvingScale.data x).2.2.1 he (fun y => (f y).1),
    dual (serial (x:=E) (y:=directed u true) hp p.dagger)⟩

end FourierSchur.RecursiveCompiler.Splice

end
end

-- Recursive Compiler Splice Size
section

/-! A dyadic precision with an exact exponent for the actual small Fourier gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Splice
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_width chain_length)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open QueryPhysical (Library)
open RowExtension (Paid)
open Ledger (serial)
open Direct (Enc)
open InitLaunch (Domain)
open RowHalvingScale (Input)
open PermutationNetwork (job)
open SignedTransposition (steps tableaux images)
open Permutation (device total start)
open MainPhysical (Ordered access joinBank)
variable {L M r w d A i m N n K e t J j k X Y Z : ℕ} {H δ ε a B : ℝ}
variable {U T V : Machine} {lib : Library} {table : ℕ → ℕ → ℕ → Library}
open Strict.UniformStop (bothWays dual)
open RecursionNode (Site convertPair)
open SignedTransposition (exchanged exchanged_fast exchanged_job)
open RowRecursionChild (cap)
variable {E : Cell} {s u : ℕ}
open RowRecursionPrint (bits)
open RowRecursionPrice (tolerance)
open Direct.Explicit
open RecursionNodePrint (usable usable_iff)

def dyadic (n N : ℕ) : ℝ := ((n:ℝ)+1)/(2:ℝ)^Binary.precision N n

theorem dyadic_ok (hn : 1≤N) (n : ℕ) :
    0 < dyadic n N ∧ dyadic n N ≤ 1/10 ∧
    capExponent n (dyadic n N) = Binary.precision N n := by
  have ht : (n:ℝ)+1 ≤ 2^bits n := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1<2) (n+1)
  refine ⟨by unfold dyadic;positivity,?_,?_⟩
  · have hp : (2:ℝ)^4 ≤ 2^(3+2*N) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [dyadic,Binary.precision,add_assoc,pow_add,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hp (show (0:ℝ)≤2^bits n by positivity)]
  · have he : dyadic n N / ((n:ℝ)+1) = reciprocal (2^Binary.precision N n) := by
      unfold dyadic reciprocal
      rw [Nat.cast_pow,Nat.cast_ofNat]
      field_simp
    rw [capExponent,he,recip_accuracy (by positivity),SmallValid.bits,Nat.clog_pow 2 _ (by decide)]

theorem log_cost (n N : ℕ) :
    Real.log (n/dyadic n N) ≤ Binary.precision N n := by
  by_cases hn : n=0
  · subst n;simp
  have hu : (n:ℝ)/dyadic n N ≤ 2^Binary.precision N n := by
    rw [dyadic,div_le_iff₀ (by positivity)]
    field_simp
    linarith
  have hg := Real.log_le_log (show 0 < (n:ℝ)/dyadic n N by unfold dyadic;positivity) hu
  rw [Real.log_pow] at hg
  exact hg.trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9]))

theorem exact_rate (ha : 0<a) (hr : RawRate a s) (hn : 2≤n) (hN : 1≤N) :
    ((Binary.callAt N n).2.length:ℝ) ≤
      baseConstant a s*(n:ℝ)^4*(Binary.precision N n:ℝ)^(s+3) := by
  obtain ⟨hd,hu,he⟩ := dyadic_ok hN n
  have h := rawLength (q:=Binary.address N n) ha hr hd hu
    (by simpa only [Binary.address,Nat.unpair_pair] using hn)
    (by simpa only [Binary.address,Nat.unpair_pair] using he.symm)
  simp only [Binary.address,Nat.unpair_pair] at h
  have hp := baseConstant_pos ha s
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (Krovi.logarithm hn hd hu).1)
      (log_cost n N) _) (by positivity))

end FourierSchur.RecursiveCompiler.Splice

end
end

-- Recursive Compiler Splice Fee
section

/-! One polynomial for small root calls and all rectangular leaves, on the binary printer's exact precision. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Splice
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_width chain_length)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open QueryPhysical (Library)
open RowExtension (Paid)
open Ledger (serial)
open Direct (Enc)
open InitLaunch (Domain)
open RowHalvingScale (Input)
open PermutationNetwork (job)
open SignedTransposition (steps tableaux images)
open Permutation (device total start)
open MainPhysical (Ordered access joinBank)
variable {L M r w d A i m N n K e t J j k X Y Z : ℕ} {H δ ε a B : ℝ}
variable {U T V : Machine} {lib : Library} {table : ℕ → ℕ → ℕ → Library}
open Strict.UniformStop (bothWays dual)
open RecursionNode (Site convertPair)
open SignedTransposition (exchanged exchanged_fast exchanged_job)
open RowRecursionChild (cap)
variable {E : Cell} {s u : ℕ}
open RowRecursionPrint (bits)
open RowRecursionPrice (tolerance)
open Direct.Explicit
open RecursionNodePrint (usable usable_iff)

theorem small_fee : ∃ C e : ℕ, 1 ≤ C ∧ 10 ≤ e ∧
    ∀ {L n : ℕ}, 1 ≤ L → 2≤n → n ≤ (L^5)^4 →
    (Binary.callAt (L^2) n).2.length ≤ C*n*L^e := by
  obtain ⟨a,ha,s,hr⟩ := rate_exists
  let C := ⌈baseConstant a s⌉₊
  have hp := baseConstant_pos ha s
  have hc : baseConstant a s ≤ (C:ℝ) := Nat.le_ceil _
  have hc' : 0<C := Nat.cast_pos (α:=ℝ) |>.mp (hp.trans_le hc)
  refine ⟨C*6^(s+3),60+20*(s+3),Nat.mul_pos hc' (by positivity),by omega,?_⟩
  intro L n hl hn ht
  have hu : n ≤ L^20 := by rwa [← pow_mul] at ht
  have hv : L^2 ≤ L^20 := Nat.pow_le_pow_right hl (by decide)
  have hb : bits n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  have hq : Binary.precision (L^2) n ≤ 6*L^20 := by
    unfold Binary.precision
    omega
  have hf := exact_rate ha hr hn (show 1≤L^2 from Nat.pow_pos (show 0<L from hl))
  have hh : n^3 ≤ L^60 := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left hu 3
  have he : (n:ℝ)^3 ≤ (L:ℝ)^60 := by exact_mod_cast hh
  have hd : (Binary.precision (L^2) n:ℝ) ≤ 6*(L:ℝ)^20 := by exact_mod_cast hq
  apply (Nat.cast_le (α:=ℝ)).mp
  refine hf.trans ?_
  push_cast
  calc
    _ = baseConstant a s*n*(n:ℝ)^3*(Binary.precision (L^2) n:ℝ)^(s+3) := by ring
    _ ≤ (C:ℝ)*n*(L:ℝ)^60*(6*(L:ℝ)^20)^(s+3) := by gcongr
    _ = _ := by rw [pow_add (L:ℝ),pow_mul (L:ℝ),mul_pow]; ring

def baseFee (C : ℕ) := Lane.coefficient*3^5+3*C

theorem leaf_fee {C : ℕ} (hd : 2≤d) (hw : 1≤w) (hl : 1≤L) (he : 10≤e)
    (hm : ((d*w:ℕ):ℝ)≤Real.exp (L^2:ℕ))
    (h : (Binary.callAt (L^2) (d*w)).2.length ≤ C*(d*w)*L^e) :
    (Permutation.bank (L^2) d w).2.length ≤ baseFee C*(d*w)*L^e := by
  have f := Permutation.named_bill hd hw (le_refl (d*w)) hm
  have hu : (L^2+2)^5 ≤ 3^5*L^e := by
    have ht : 1≤L^2 := Nat.pow_pos (show 0<L from hl)
    apply (Nat.pow_le_pow_left (by omega : L^2+2≤3*L^2) 5).trans
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl he)
  refine f.trans ((Nat.add_le_add (Nat.mul_le_mul_left _ hu) (Nat.mul_le_mul_left 3 h)).trans ?_)
  unfold baseFee
  exact le_of_eq (by ring)

end FourierSchur.RecursiveCompiler.Splice

end
end

-- Recursive Compiler Splice Leaf
section

/-! Actual direct circuits used for the base case and for oriented rectangular leaves. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Splice
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_width chain_length)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open QueryPhysical (Library)
open RowExtension (Paid)
open Ledger (serial)
open Direct (Enc)
open InitLaunch (Domain)
open RowHalvingScale (Input)
open PermutationNetwork (job)
open SignedTransposition (steps tableaux images)
open Permutation (device total start)
open MainPhysical (Ordered access joinBank)
variable {L M r w d A i m N n K e t J j k X Y Z : ℕ} {H δ ε a B : ℝ}
variable {U T V : Machine} {lib : Library} {table : ℕ → ℕ → ℕ → Library}
open Strict.UniformStop (bothWays dual)
open RecursionNode (Site convertPair)
open SignedTransposition (exchanged exchanged_fast exchanged_job)
open RowRecursionChild (cap)
variable {E : Cell} {s u : ℕ}
open RowRecursionPrint (bits)
open RowRecursionPrice (tolerance)
open Direct.Explicit
open RecursionNodePrint (usable usable_iff)

def leaf (z : ℕ) :=
  let L := Nat.clog 2 z.unpair.1.unpair.1
  let d := z.unpair.2.unpair.2.unpair.1
  let w := z.unpair.2.unpair.2.unpair.2.unpair.1
  Permutation.bank (L^2) d w

def small (z : ℕ) :=
  let L := Nat.clog 2 z.unpair.1.unpair.1
  Binary.callAt (L^2) z.unpair.2.unpair.1

theorem leaf_print : Printed leaf := by
  have q := TMPair.unpair.comp TMPair.unpair.fst
  have v := TMPair.unpair.comp TMPair.unpair.snd
  have u := TMPair.unpair.comp v.snd
  have y := TMPair.unpair.comp u.snd
  have l := RowHalvingPrint.small_clog.comp q.fst
  exact Lane.rectangle_print (max_fast (fast_const 2) (nprod u.fst y.fst))
    (max_fast (fast_const 2) u.fst) y.fst (l.pow 2)
    (fun _ => le_max_left _ _) (fun _ => le_max_left _ _)

theorem small_print : Printed small :=
  Binary.callAt_print ((RowHalvingPrint.small_clog.comp
    (TMPair.unpair.comp TMPair.unpair.fst).fst).pow 2).binary
      (TMPair.unpair.comp TMPair.unpair.snd).fst

theorem leaf_at (L M d w A i : ℕ) :
    leaf (job L M d w A i) = Permutation.bank (L^2) d w := by
  simp only [leaf,job,Nat.unpair_pair,Nat.clog_pow 2 _ (by decide)]

theorem small_at (L M d w A i : ℕ) :
    small (job L M d w A i) = Binary.callAt (L^2) M := by
  simp only [small,job,Nat.unpair_pair,Nat.clog_pow 2 _ (by decide)]

def cheap (C e : ℕ) := ∀ {L n : ℕ}, 1≤L → 2≤n → n ≤ (L^5)^4 →
    (Binary.callAt (L^2) n).2.length ≤ C*n*L^e

theorem tiny_length (hn : n<2) (N : ℕ) :
    (Binary.callAt N n).2.length = 0 := by
  have h : rawCount (Binary.address N n) = 0 := by
    simp only [rawCount,Binary.address,Nat.unpair_pair];omega
  simp [Binary.callAt,rawCapacity,h,rowRange]
  rfl

theorem direct_case {C : ℕ} (hc : cheap C e) (hl : 1≤L) (hm : M≤(L^5)^4)
    (ha : (a+1)*L ≤ ((L^2:ℕ):ℝ)) (w A i : ℕ) :
    let u := small (job L M M w A i)
    u.2.length ≤ C*M*L^e ∧
    ∃ h : RectRegisters.W M ≤ u.1, Restricted.Action (F:=u) w h (tolerance a L/8) := by
  dsimp only
  rw [small_at]
  refine ⟨?_,Binary.action ha M w⟩
  by_cases ht : 2≤M
  · exact hc hl ht hm
  · rw [tiny_length (by omega : M<2)]
    omega

end FourierSchur.RecursiveCompiler.Splice

end
end

-- Recursive Compiler Splice Act
section

/-! All direct leaves on the actual traversal, including capacities zero and one of the small branch. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Splice
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_width chain_length)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open QueryPhysical (Library)
open RowExtension (Paid)
open Ledger (serial)
open Direct (Enc)
open InitLaunch (Domain)
open RowHalvingScale (Input)
open PermutationNetwork (job)
open SignedTransposition (steps tableaux images)
open Permutation (device total start)
open MainPhysical (Ordered access joinBank)
variable {L M r w d A i m N n K e t J j k X Y Z : ℕ} {H δ ε a B : ℝ}
variable {U T V : Machine} {lib : Library} {table : ℕ → ℕ → ℕ → Library}
open Strict.UniformStop (bothWays dual)
open RecursionNode (Site convertPair)
open SignedTransposition (exchanged exchanged_fast exchanged_job)
open RowRecursionChild (cap)
variable {E : Cell} {s u : ℕ}
open RowRecursionPrint (bits)
open RowRecursionPrice (tolerance)
open Direct.Explicit
open RecursionNodePrint (usable usable_iff)

theorem bank_result {C : ℕ} (hc : cheap C e) (he : 10≤e) (hl : 1≤L)
    (hd : 2≤d) (hv : 1≤w) (hg : d*w ≤ (L^5)^4) (hx : ((d*w:ℕ):ℝ) ≤ Real.exp (L^2:ℕ))
    (ha : (a+1)*L ≤ ((L^2:ℕ):ℝ)) (A i : ℕ) (h : M=d*w) :
    let u := leaf (job L M d w A i)
    ∃ hd : 2≤d,
      Enc u M d w (by omega) (tolerance a L) ∧
      u.2.length ≤ baseFee C * M * L^e := by
  subst M
  intro u
  have h₂ : 2≤d*w := hd.trans (Nat.le_mul_of_pos_right _ hv)
  have ff := leaf_fee hd hv hl he hx (hc hl h₂ hg)
  have fu : Enc (Permutation.bank (L^2) d w) (d*w) d w (by omega) (tolerance a L) := by
    rw [Permutation.bank_eq hd hv]
    exact Lane.rectangle_run h₂ hd hv ha
  have hu : u = Permutation.bank (L^2) d w := leaf_at ..
  rw [hu]
  exact ⟨hd,fu,ff⟩

theorem leaf_case {C : ℕ} (hc : cheap C e) (he : 10≤e) (hu : usable L m r)
    (hm : (m:ℝ)≤Real.exp L) (ha : (a+1)*L ≤ ((L^2:ℕ):ℝ))
    (hq : Site.leaf d w ∈ RecursionNode.program L m r) (A i : ℕ) :
    let u := leaf (job L (RowRecursionChild.cap m d w) d w A i)
    ∃ hd : 2≤d,
      Enc u (RowRecursionChild.cap m d w) d w (by omega) (tolerance a L) ∧
      u.2.length ≤ baseFee C * RowRecursionChild.cap m d w * L^e := by
  have hd := RecursiveTransform.Rectangle.height hu hq
  obtain ⟨hl,hw,hr,hm'⟩ := (usable_iff ..).mp hu
  obtain ⟨hv,_,hw',hh,hf⟩ := (RecursionNode.schedule (by omega : 4≤L) hw hr hm').1 _ hq
  have h₂ : 2≤d*w := hd.trans (Nat.le_mul_of_pos_right _ hv)
  have hg : d*w ≤ (L^5)^4 := by
    have hg := Nat.mul_le_mul hh (hw'.trans hh)
    rwa [← pow_two,← pow_mul] at hg
  have hx : ((d*w:ℕ):ℝ) ≤ Real.exp (L^2:ℕ) :=
    (Nat.cast_le.mpr hf).trans (hm.trans (Real.exp_le_exp.mpr
      (Nat.cast_le.mpr (Nat.le_self_pow (by decide) _))))
  exact bank_result hc he (by omega) hd hv hg hx ha A i (min_eq_right hf)

theorem direct_programs :
    Printed small ∧ Printed leaf ∧ ∃ C e : ℕ, 0<C ∧ 10≤e ∧
    ∀ {L m r : ℕ}, usable L m r → (m:ℝ)≤Real.exp L →
    ∀ a : ℝ, (a+1)*L ≤ ((L^2:ℕ):ℝ) → ∀ A i : ℕ,
    (m ≤ (L^5)^4 →
      let u := small (job L m m r A i)
      u.2.length ≤ C*m*L^e ∧
      ∃ h : RectRegisters.W m ≤ u.1, Restricted.Action (F:=u) r h (tolerance a L/8)) ∧
    ∀ d w : ℕ, Site.leaf d w ∈ RecursionNode.program L m r →
      let u := leaf (job L (RowRecursionChild.cap m d w) d w A i)
      ∃ hd : 2≤d, Enc u (RowRecursionChild.cap m d w) d w (by omega) (tolerance a L) ∧
        u.2.length ≤ baseFee C * RowRecursionChild.cap m d w * L^e := by
  obtain ⟨C,e,hc,he,h⟩ := small_fee
  refine ⟨small_print,leaf_print,C,e,hc,he,?_⟩
  intro L m r hu hm a ha A i
  have hl := ((usable_iff ..).mp hu).1
  exact ⟨fun hx => direct_case h (by omega) hx ha r A i,
    fun _ _ hq => leaf_case h he hu hm ha hq A i⟩

end FourierSchur.RecursiveCompiler.Splice

end
end
