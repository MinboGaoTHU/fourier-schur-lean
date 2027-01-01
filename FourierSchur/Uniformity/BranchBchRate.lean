import FourierSchur.Uniformity.StageIOBounds
import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.Uniformity.DenseIOLayoutMap
import FourierSchur.Uniformity.GridOffset
import FourierSchur.Recursion.RecursiveTransformFrontOrder

-- Small Uniform Chronology Branch Bch Rate
section

/-! # The conversion and compact circuits fit the stated n min(n,d)^4 polylogarithmic bound -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open Tableaux (SYT Cell SchurLabel Word)
open SmallFourier (grow Covers)
open CanonicalGT (amplitude)

open SmallFourier (grow_inv grow_inv_last extra old)
variable {x : Word n D}

open SchurCode (wires input output)
open GateBounds (schur)
open BitCircuit (width)

open FourierSchur.Uniform (Instance params)
variable {q p : ℕ} {q' : ℕ → ℕ}

variable {κ β L : ℝ}

theorem bch_conversion_cost (hn : 2≤n) (hd : 2≤D) :
    comparisonOrder n D ≤ 96000000006600*bchAmount n D*(Nat.clog 2 n)^4 := by
  have hm : 1≤min n D := by omega
  have hr : min n D ≤ (min n D)^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hm (show 1≤(4:ℕ) by decide)
  have ha : (min n D)^2 ≤ n*(min n D)^4 := by
    rw [sq]
    exact Nat.mul_le_mul (min_le_left _ _) hr
  have hb := Nat.mul_le_mul_left n hr
  unfold comparisonOrder bchAmount
  apply Nat.mul_le_mul_right
  omega

theorem bch_conversion_rate (hn : 2≤n) (hd : 2≤D) (he : 0<ε) (hu : ε≤1/10) :
    (comparisonOrder n D:ℝ) ≤ bchCost n D * (96000000006600*3^4*Real.log (n/ε)^5) := by
  have hp : (comparisonOrder n D:ℝ) ≤
      96000000006600*(bchAmount n D:ℝ)*(Nat.clog 2 n:ℝ)^4 := by
    exact_mod_cast bch_conversion_cost hn hd
  have hh := Krovi.alphabet (show (0:ℝ)<1 by norm_num) hn hn he hu (by rw [Real.rpow_one])
  norm_num at hh
  have h : (Nat.clog 2 n:ℝ) ≤ 3*Real.log (n/ε) := hh
  have hL := (Krovi.logarithm hn he hu).1
  have h₁ := pow_le_pow_left₀ (by positivity) h 4
  have h₂ := pow_le_pow_right₀ hL (show 4≤(5:ℕ) by decide)
  rw [bchAmount_eq] at hp
  apply hp.trans
  have ha := bchCost_nonneg n D
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0≤96000000006600*bchCost n D)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₂ (by positivity)) ha)
  exact le_of_eq (by ring)

theorem bch_alphabet_rate (hβ : 0<β) (hn : 2≤n) (hd : 2≤D) (he : 0<ε) (hu : ε≤1/10)
    (hD : (D:ℝ)≤(n:ℝ)^β) :
    bchCost n D ≤ (2*β+2)*n*((min n D:ℕ):ℝ)^4*Real.log (n/ε) := by
  have hL := (Krovi.logarithm hn he hu).1
  have h₂ := Krovi.alphabet hβ hn hd he hu hD
  have hR : (1:ℝ) ≤ ((min n D:ℕ):ℝ)^4 :=
    one_le_pow₀ (by exact_mod_cast (show 1≤min n D by omega))
  have hr := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) n) hR
  have ha := mul_le_mul hr h₂ (by positivity) (by positivity)
  have hb := le_mul_of_one_le_right (by positivity :
    0≤(n:ℝ)*((min n D:ℕ):ℝ)^4) hL
  exact (add_le_add ha hb).trans_eq (by ring)

def bchFactor (β : ℝ) :=
  (2*β+2)*(bchConstant*8^5+96000000006600*3^4)

theorem bchFactor_pos (hβ : 0<β) : 0<bchFactor β := by
  have := bchConstant_pos
  unfold bchFactor
  positivity

theorem bch_full_rate (hβ : 0<β) (hn : 2≤n) (hd : 2≤D) (he : 0<ε) (hu : ε≤1/10)
    (hD : (D:ℝ)≤(n:ℝ)^β) :
    ((bchProgram (schurTighter (bchRequest n D ε))).length:ℝ)+comparisonOrder n D ≤
      bchFactor β*n*((min n D:ℕ):ℝ)^4*Real.log (n/ε)^6 := by
  apply (add_le_add (bch_compact_rate hn hd he hu) (bch_conversion_rate hn hd he hu)).trans
  rw [← mul_add]
  have := bchConstant_pos
  have hl := zero_lt_one.trans_le (Krovi.logarithm hn he hu).1
  apply (mul_le_mul_of_nonneg_right (bch_alphabet_rate hβ hn hd he hu hD)
    (by positivity)).trans_eq
  unfold bchFactor
  ring

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Bch Dual
section

/-! # The identical uniform circuit and its adjoint satisfy both channel inequalities -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open Tableaux (SYT Cell SchurLabel Word)
open SmallFourier (grow Covers)
open CanonicalGT (amplitude)

open SmallFourier (grow_inv grow_inv_last extra old)
variable {x : Word n D}

open SchurCode (wires input output)
open GateBounds (schur)
open BitCircuit (width)

open FourierSchur.Uniform (Instance params)
variable {q p : ℕ} {q' : ℕ → ℕ}

variable {κ β L : ℝ}

def bchCompact (n D : ℕ) (ε : ℝ) := bchProgram (schurTighter (bchRequest n D ε))
def bchBill (n D : ℕ) (ε : ℝ) : ℝ := (bchCompact n D ε).length + (comparisonOrder n D:ℝ)

theorem bch_error (hn : 2≤n) (hd : 2≤D) (he : 0<ε) (hu : ε≤1/10) :
    CleanImplements (bchCompact n D ε) (Physical.Source n D) (Bridge.ideal n D) (ε/2) := by
  obtain ⟨hq,hr,_⟩ := bchRequest_control he hu
  obtain ⟨R,hs,hc⟩ := bchProgram_action (schurTighter (bchRequest n D ε)) hn hd
    (show 0<2*⌈1/ε⌉₊ by omega)
  apply (Bridge.clean_iff (n:=n) (d:=D) (bchCompact n D ε)).mpr
  intro u v hv hx
  apply (hc.clean hs hv hx).trans
  simp only [bchRequest,schurTighter,Nat.cast_mul,Nat.cast_ofNat]
  rw [mul_comm (2:ℝ),← div_div]
  exact div_le_div_of_nonneg_right hr (by norm_num)

theorem bch_dual_output (hn : 2≤n) (hd : 2≤D) (he : 0<ε) (hu : ε≤1/10)
    (hG : bchBill n D ε ≤ κ) :
    (schur Main.data n D).both κ (ε/2) ∧
    PrintedOccupied hn hd κ ε (printedSchur bchProgram (bchRequest n D ε)) := by
  have hs := bch_error hn hd he hu
  constructor
  · apply GateBounds.reverse
    exact ⟨_,bchCompact n D ε,(le_add_of_nonneg_right (by positivity :
      0≤(comparisonOrder n D:ℝ))).trans hG,(Bridge.clean_iff _).mp hs⟩
  obtain ⟨h₁,h₂⟩ := ledgerRequest_eq hn hd
  have hp := indexed_serial hn hd he.le (bchCompact n D ε) le_rfl hs
    (degree_ge _) (ledgerDimension_ge _) h₁ h₂
  obtain ⟨hi,ho,hf,hg,hc⟩ := hp
  exact ⟨hi,ho,hf.trans hG,hg.trans hG,hc⟩

theorem bch_unrestricted (hn : 2≤n) (hd : 2≤D) (he : 0<ε) (hu : ε≤1/10) :
    let G := bchCost n D * ((bchConstant*8^5+96000000006600*3^4)*Real.log (n/ε)^5)
    (schur Main.data n D).both G (ε/2) ∧
    PrintedOccupied hn hd G ε (printedSchur bchProgram (bchRequest n D ε)) := by
  apply bch_dual_output hn hd he hu
  exact (add_le_add (bch_compact_rate hn hd he hu)
    (bch_conversion_rate hn hd he hu)).trans_eq (by ring)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch J One
section

/-! # Lemma J.1 with the BCH construction, positive GT phases, and uniform generation -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open Tableaux (SYT Cell SchurLabel Word)
open SmallFourier (grow Covers)
open CanonicalGT (amplitude)

open SmallFourier (grow_inv grow_inv_last extra old)
variable {x : Word n D}

open SchurCode (wires input output)
open GateBounds (schur)
open BitCircuit (width)

open FourierSchur.Uniform (Instance params)
variable {q p : ℕ} {q' : ℕ → ℕ}

variable {κ β L : ℝ}

/-- One uniform pair of generators for the BCH circuits, also in the full
occupied GT and prefix-partition encoding.  The reciprocal input is exactly
the ceiling of the inverse requested tolerance. -/
theorem lemma_J_1_generated (hβ : 0<β) :
    ∃ K : ℝ, 0<K ∧ ∃ (L : Instance → ℕ) (U : ∀ x, Circuit (L x)),
      Uniform params L U ∧ Uniform params L (fun x => dagger (U x)) ∧
      ∀ (n D : ℕ) (ε : ℝ) (hn : 2≤n) (hd : 2≤D),
        (D:ℝ) ≤ (n:ℝ)^β → 0<ε → ε≤1/10 →
          let G := K*n*((min n D:ℕ):ℝ)^4*Real.log (n/ε)^6
          (schur Main.data n D).both G (ε/2) ∧
          PrintedOccupied hn hd G ε (U (n,D,⌈1/ε⌉₊)) := by
  have h := printedSchur_uniform bchProgram_uniform
  exact ⟨bchFactor β,bchFactor_pos hβ,_,_,h,TMAdjoint.uniform_dagger h,
    fun _ _ _ hn hd hD he hu =>
      bch_dual_output hn hd he hu (bch_full_rate hβ hn hd he hu hD)⟩

/-- Full Schur change of basis over a polynomial-size alphabet with all
conversion gates charged. The two channel estimates retain clean padding
and apply to arbitrary coherent inputs. -/
theorem lemma_J_1 (hβ : 0<β) :
    ∃ K : ℝ, 0<K ∧ ∀ (n D : ℕ) (ε : ℝ) (hn : 2≤n) (hd : 2≤D),
      (D:ℝ) ≤ (n:ℝ)^β → 0<ε → ε≤1/10 →
      (schur Main.data n D).both (K*n*((min n D:ℕ):ℝ)^4*Real.log (n/ε)^6) (ε/2) ∧
      OccupiedBound hn hd (K*n*((min n D:ℕ):ℝ)^4*Real.log (n/ε)^6) ε := by
  obtain ⟨K,hK,L,U,_,_,h⟩ := lemma_J_1_generated hβ
  refine ⟨K,hK,?_⟩
  intro n D ε hn hd hD he hu
  obtain ⟨ht,hi,ho,hg,hb,hs⟩ := h n D ε hn hd hD he hu
  exact ⟨ht,_,hi,ho,U _,hg,hb,hs⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Turn
section

/-! # A printed controlled quarter turn for width-masked binary digits -/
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

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

theorem fisher_split (i j : Fin n) (hij : i ≠ j) (ψ : Space n)
    (h : ∀ x : Bits n, x i = true → ψ x = 0) (x : Bits n) :
    run (turning i j hij (Real.pi/4)) ψ x =
      if x j then ψ (Function.update x i false) / (Real.sqrt 2 : ℂ) else ψ x := by
  let e := bitLayout i
  let t := controlDigit i j hij
  have hi : e (.inl 0) = i := bitLayout_index i
  have ht : e (.inr t) = j := (digit_exists i j hij).choose_spec
  have hx (φ : Space n) :
      φ x = split e φ (Model.splitBits e x).1 (Model.splitBits e x).2 :=
    by rw [split_apply,Equiv.symm_apply_apply]
  change run (digitGate e t (COneRotation.rotate (Real.pi/4))) _ _ = _
  rw [hx (run _ _),digitGate_run,splitBits_inactive,ht]
  split
  · change COneRotation.turn _ _ _ = _
    have hz := h (Function.update x i true) (by simp)
    have hs : (Real.sqrt 2:ℂ)^2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hr : (Real.sqrt 2:ℂ) ≠ 0 := by norm_cast; positivity
    rcases SKTwoRotation.bit_cases (Model.splitBits e x).2 with he|he <;>
      rw [he] <;> simp only [COneRotation.turn_lo,COneRotation.turn_hi,split_pack,
        UniformDigitStart.set_at,hi,Real.sin_pi_div_four,Real.cos_pi_div_four]
      <;> simp [SKTwoRotation.lo,SKTwoRotation.hi,hz] <;> field_simp <;> rw [hs]
  exact (hx ψ).symm

theorem fisher_split_print {i j : ∀ z, Fin (W z)} (hij : ∀ z, i z ≠ j z)
    (hw : Fast W) (hi : Fast (fun z => (i z).val)) (hj : Fast (fun z => (j z).val)) :
    Uniform parameters W (fun z => turning (i z) (j z) (hij z) (Real.pi/4)) := by
  apply turning_print hij hw hi hj
  · have ha : Printable (fun _ : ℕ × Ix × Ix => Real.pi/(2*2)) :=
      Printable.divide printable_pi (Exact.two.mul Exact.two) (by intro; norm_num)
    rw [show (4:ℝ) = 2*2 by norm_num]
    exact @ha
  intro z
  rw [abs_of_pos (by positivity)]
  linarith [Real.pi_lt_four]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Launch
section

/-! # A single printed layer on the low digits of a retained binary bound -/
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

open UniformDigitStart (raw dst ctl Allowed)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (raw_surj raw_up off_bit on_bit depth scale allowed_le count_flags)
open NandCompiler (separate)

def fisherWire (hw : 0<w) (k : ℕ) : Fin w :=
  ⟨min k (w-1),by omega⟩

def fisherPiece (hw : 0<w) (k : ℕ) : Circuit (w+w+w) :=
  turning (dst (fisherWire hw k)) (ctl (fisherWire hw k))
    (Ne.symm (separate _ _ _ _)) (Real.pi/4)

def fisherLaunch (hw : 0<w) (k : ℕ) := (List.range k).flatMap (fisherPiece hw)

theorem fisherLaunch_length (hw : 0<w) (k : ℕ) : (fisherLaunch hw k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fisherLaunch,List.range_succ,List.flatMap_append,List.length_append]
    exact congrArg (· + 1) ih

theorem fisherLaunch_print (hw : Fast W) (hp : ∀ z, 0<W z) :
    Uniform parameters (fun z => W z+W z+W z) (fun z => fisherLaunch (hp z) (W z)) := by
  let G := fun z => fisherPiece (hp z)
  have hW := hw.comp TMPair.unpair.fst
  have hk := min_binary TMPair.unpair.snd (nat_sub.comp (hW.pair (fast_const 1)))
  apply uniform_range G (nplus (nplus hw hw) hw) hw
  · exact fun z => (fisherLaunch_length (hp z) (W z)).symm.le
  apply fisher_split_print
  · exact nplus (nplus hW hW) hW
  · exact nplus (nplus hW hW) hk
  exact nplus hW hk

def fisherLow (w k : ℕ) := (Finset.univ : Finset (Fin w)).filter (fun i => i.val<k)

theorem fisherLaunch_run (hw : 0<w) (hk : k≤w) :
    ∀ x f u v y : Bits w, run (fisherLaunch hw k) (ket (raw x f (zeros w))) (raw u v y) =
      if u = x ∧ v = f ∧ Allowed (fisherLow w k) f y then
        (Real.sqrt 2 : ℂ)⁻¹ ^ UniformDigitStart.count (fisherLow w k) f else 0 := by
  induction k with
  | zero =>
    intro x f u v y
    have h : Allowed ∅ f y ↔ y = zeros w := by simp [Allowed,funext_iff,zeros]
    rw [show fisherLow w 0 = ∅ by simp [fisherLow]]
    change ket _ _ = _
    simp [h,ket,raw,join_eq,UniformDigitStart.count,and_assoc]
  | succ k ih =>
    let j : Fin w := fisherWire hw k
    have hj' : j.val = k := Nat.min_eq_left (by omega)
    let L := fisherLow w k
    have hj : j ∉ L := by simp [L,fisherLow,hj']
    have hl : fisherLow w (k+1) = insert j L := by
      ext i
      simp [L,fisherLow,Fin.ext_iff,hj']
      omega
    let c := fisherLaunch hw k
    have he := ih (by omega)
    rw [hl,show fisherLaunch hw (k+1) = c ++ fisherPiece hw k by
      simp [c,fisherLaunch,List.range_succ]]
    intro x f u v y
    have hz : ∀ b, b (dst j) = true → run c (ket (raw x f (zeros w))) b = 0 := by
      intro b hb
      obtain ⟨a,b,y,rfl⟩ := raw_surj b
      rw [he,if_neg]
      intro h'
      rw [raw,dst,join_right] at hb
      exact hj (h'.2.2 j hb).1
    rw [run_append,fisherPiece,fisher_split _ _ _ _ hz,raw_up,he,he]
    have hv : raw u v y (ctl j) = v j := by simp [raw,ctl,join_left,join_right]
    rw [hv]
    by_cases hf : v = f
    · subst v
      cases e : f j with
      | false => simp [off_bit _ _ _ _ e,UniformDigitStart.count,Finset.filter_insert,e,L]
      | true =>
        have heq : UniformDigitStart.count (insert j L) f = UniformDigitStart.count L f + 1 := by
          simp [UniformDigitStart.count,Finset.filter_insert,e,hj]
        simp [on_bit _ _ _ _ e,heq,pow_succ,div_eq_mul_inv]
        rfl
    · simp [hf]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Test
section

/-! # Integer threshold for tuning the dense success amplitude to one half -/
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

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

inductive FisherArg where
  | limit | mask | choice | sample | range | coin

def fisherValues (m : ℕ) (x f y : Word w) (t : Word p) (c : Bool) : FisherArg → BitVec m
  | .limit => BitVec.ofNat m x.val
  | .mask => BitVec.ofNat m f.val
  | .choice => BitVec.ofNat m y.val
  | .sample => BitVec.ofNat m t.val
  | .range => BitVec.ofNat m (2^p)
  | .coin => BitVec.ofNat m c.toNat

def fisherRad (x f : Word w) := radicalAverage (f.val+1) (4*(x.val+1))
def fisherBit (x f y : Word w) (t : Word p) (c : Bool) :=
  if y≤x ∧ radicalTest (f.val+1) (4*(x.val+1)) (2^p) t.val then false else c

def fisherExpr : WordExpr FisherArg :=
  ePick (eAnd (eLess (.var .choice) (.var .limit+1))
    (eLess ((WordExpr.var .sample * .var .sample) * (.num 4 * (.var .limit+1)))
      ((WordExpr.var .range * .var .range) * (.var .mask+1)))) 0 (.var .coin)

def fisherBits (w p : ℕ) := judgeWidth 1 (w+2) p

theorem fisherBits_pos (w p : ℕ) : 0 < fisherBits w p := Nat.succ_pos _

theorem fisherExpr_eval (x f y : Word w) (t : Word p) (c : Bool) :
    ExprFlag (fisherValues (fisherBits w p) x f y t c) fisherExpr (fisherBit x f y t c = true) := by
  let m := fisherBits w p
  let V := fisherValues m x f y t c
  have hw : 0<m := fisherBits_pos _ _
  have hx : ExprVal V (.var .limit) x.val := (BitVec.ofInt_natCast _ _).symm
  have hf : ExprVal V (.var .mask) f.val := (BitVec.ofInt_natCast _ _).symm
  have hy : ExprVal V (.var .choice) y.val := (BitVec.ofInt_natCast _ _).symm
  have ht : ExprVal V (.var .sample) t.val := (BitVec.ofInt_natCast _ _).symm
  have hq : ExprVal V (.var .range) ((2^p:ℕ):ℤ) := (BitVec.ofInt_natCast _ _).symm
  have hc : ExprVal V (.var .coin) c.toNat := (BitVec.ofInt_natCast _ _).symm
  have hr : 2^w ≤ (2:ℕ)^((w+2)*1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hX := Nat.add_one_le_of_lt x.isLt
  have h₁ : 4*(x.val+1) ≤ 2^((w+2)*1) := by
    rw [Nat.mul_one,pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ hX

  have h₂ : f.val+1 ≤ 2^((w+2)*1) := f.isLt.trans_le hr
  have hx' : ExprVal V (.var .limit+1) (↑(x.val+1:ℕ):ℤ) :=
    by simpa using eAdd hx (eOne _)
  have hf' : ExprVal V (.var .mask+1) (↑(f.val+1:ℕ):ℤ) :=
    by simpa using eAdd hf (eOne _)
  have hd : ExprVal V (.num 4*(.var .limit+1)) (↑(4*(x.val+1):ℕ):ℤ) :=
    by simpa using eMul (eNat V 4) hx'
  have hi (i : ℕ) (hi : i≤2^w) : SmallInt m i := by
    simpa [m,fisherBits] using judge_small (hi.trans hr) (show 1≤(2:ℕ)^p from one_le_pow₀ (by decide))
  have hA := eLt hw hy hx' (hi _ y.isLt.le) (hi _ hX)
  have hB := eLt hw (eMul (eMul ht ht) hd) (eMul (eMul hq hq) hf')
    (judge_small h₁ t.isLt.le) (judge_small h₂ (le_refl _))
  have he := eChoose (eAnd_val hA hB) (eZero _) hc
  unfold ExprFlag fisherExpr
  convert he using 1
  have hs : (↑y.val:ℤ) < ↑(x.val+1:ℕ) ↔ y≤x := by rw [Fin.le_def];omega
  have hv : (t.val:ℤ)*t.val*↑(4*(x.val+1):ℕ) <
      (↑(2^p:ℕ):ℤ)*↑(2^p:ℕ)*↑(f.val+1:ℕ) ↔
      radicalTest (f.val+1) (4*(x.val+1)) (2^p) t.val := by
    unfold radicalTest
    rw [and_iff_right (by omega),sq,sq]
    norm_cast
  simp only [hs,hv,fisherBit]
  split <;> cases c <;> simp

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Map
section

/-! # Reversible sign test on the data, output and uniform sampling registers -/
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

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

abbrev fisherPortWidth (w p : ℕ) := w+w+w+(p+1)

def fisherDeck (x f y : Word w) (t : Word p) (c : Bool) : Bits (fisherPortWidth w p) :=
  join (raw (code (BitVec.ofFin x)) (code (BitVec.ofFin f)) (code (BitVec.ofFin y)))
    (join (code (BitVec.ofFin t)) (fun _ : Fin 1 => c))

def fisherPorts (w p : ℕ) : FisherArg → ℕ → ℕ
  | .limit => zeroHigh (fisherPortWidth w p) w (fun i => 0+i)
  | .mask => zeroHigh (fisherPortWidth w p) w (fun i => w+i)
  | .choice => zeroHigh (fisherPortWidth w p) w (fun i => w+w+i)
  | .sample => zeroHigh (fisherPortWidth w p) p (fun i => w+w+w+i)
  | .range => powerWord (fisherPortWidth w p) p
  | .coin => zeroHigh (fisherPortWidth w p) 1 (fun i => w+w+w+p+i)

theorem fisherPorts_safe (w p : ℕ) (r : FisherArg) :
    Accepts (fisherPortWidth w p+2) (fisherBits w p) (fisherPorts w p r) := by
  have hz : fisherPortWidth w p < fisherPortWidth w p + 2 := by omega
  cases r with
  | limit => exact zeroHigh_safe hz ((seq_at 0 w).weaken (by unfold fisherPortWidth;omega)) _
  | mask => exact zeroHigh_safe hz ((seq_at w w).weaken (by unfold fisherPortWidth;omega)) _
  | choice => exact zeroHigh_safe hz ((seq_at (w+w) w).weaken (by unfold fisherPortWidth;omega)) _
  | sample => exact zeroHigh_safe hz ((seq_at (w+w+w) p).weaken (by unfold fisherPortWidth;omega)) _
  | range => exact power_safe le_rfl _ _
  | coin => exact zeroHigh_safe hz ((seq_at (w+w+w+p) 1).weaken (by unfold fisherPortWidth;omega)) _

theorem fisherPorts_run (h : AtBits v 0 (fisherDeck x f y t c))
    (hz : FixedPair v (fisherPortWidth w p)) (r : FisherArg) :
    Stores v (fisherPorts w p r) (fisherValues (fisherBits w p) x f y t c r) := by
  obtain ⟨hx,ht⟩ := at_join.mp h
  obtain ⟨hx,hy⟩ := at_join.mp hx
  obtain ⟨hx,hf⟩ := at_join.mp hx
  obtain ⟨ht,hc⟩ := at_join.mp ht
  rw [Nat.zero_add] at hf hy ht hc
  have he {i j : ℕ} {b : BitVec j} (h : AtBits v i (code b)) :
      Stores v (zeroHigh (fisherPortWidth w p) j (fun k => i+k))
        (BitVec.ofNat (fisherBits w p) b.toNat) := by
    rw [BitVec.ofNat_toNat]
    exact zeroHigh_stores hz (stores_code.mpr h) _
  cases r with
  | limit => exact he hx
  | mask => exact he hf
  | choice => exact he hy
  | sample => exact he ht
  | range => exact power_stores hz _ _
  | coin =>
    have hh : AtBits v (w+w+w+p) (code (BitVec.ofNat 1 c.toNat)) := by
      intro i
      change Fin 1 at i
      obtain rfl := Subsingleton.elim i 0
      cases c <;> exact hc 0
    have hu := he hh
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by cases c <;> decide)] at hu
    exact hu

def fisherMap (w p : ℕ) : BinaryMap (fisherPortWidth w p) 2 where
  count := 2+exprFee (fisherBits w p) fisherExpr
  rows := concatAt 2 firstPair (exprRows (fisherPortWidth w p) (fisherBits w p)
    (fisherPorts w p) (fisherPortWidth w p+2) fisherExpr)
  out := fun _ => exprPort (fisherPortWidth w p) (fisherBits w p)
    (fisherPorts w p) (fisherPortWidth w p+2) fisherExpr 0
  pos := by decide
  safe := concat_safe (firstPair_safe _)
    (expr_safe fisherExpr (fisherBits_pos _ _) le_rfl (fisherPorts_safe w p))
  ready := fun _ _ => by
    rw [← Nat.add_assoc]
    exact expr_before fisherExpr le_rfl (fisherPorts_safe w p) 0 (fisherBits_pos _ _)

theorem fisherMap_run (x f y : Word w) (t : Word p) (c : Bool) :
    ComputesBits (fisherMap w p) (fisherDeck x f y t c) (fun _ => fisherBit x f y t c) := by
  intro v hv hr i
  obtain ⟨h₁,h₂⟩ := concat_run hr
  have hz := firstPair_run h₁
  have hs := expr_run fisherExpr (fisherBits_pos _ _) hz (fisherPorts_run hv hz) h₂
  have he := flagAt (fisherBits_pos _ _) (fisherExpr_eval x f y t c) hs
  rw [Bool.decide_eq_true] at he
  exact he

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Map TM
section

/-! # Uniform digital implementation of every amplitude threshold -/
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

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

theorem fisherPortWidth_fast (hw : Fast W) (hp : Fast P) :
    Fast (fun z => fisherPortWidth (W z) (P z)) :=
  nplus (nplus (nplus hw hw) hw) (nplus hp (fast_const 1))

theorem fisherBits_fast (hw : Fast W) (hp : Fast P) :
    Fast (fun z => fisherBits (W z) (P z)) :=
  judgeWidth_fast (fast_const 1) (nplus hw (fast_const 2)) hp

theorem fisherPorts_fast (hw : Fast W) (hp : Fast P) (r : FisherArg) :
    TableBits (fun z => fisherPorts (W z) (P z) r) := by
  have hz := fisherPortWidth_fast hw hp
  have hx := nplus hw hw
  have hy := nplus hx hw
  intro j hj
  cases r with
  | limit => exact zeroHigh_fast hz hw (fun {_} hi => nplus (fast_const 0) hi) hj
  | mask => exact zeroHigh_fast hz hw (fun {_} hi => nplus hw hi) hj
  | choice => exact zeroHigh_fast hz hw (fun {_} hi => nplus hx hi) hj
  | sample => exact zeroHigh_fast hz hp (fun {_} hi => nplus hy hi) hj
  | range => exact powerWord_fast hz hp hj
  | coin => exact zeroHigh_fast hz (fast_const 1) (fun {_} hi => nplus (nplus hy hp) hi) hj

theorem fisherRows_fast (hw : Fast W) (hp : Fast P) :
    TableRows (fun z => (fisherMap (W z) (P z)).rows) := by
  have hz := fisherPortWidth_fast hw hp
  intro j hj
  exact concat_fast (fast_const 2) firstPair_fast
    (exprRows_fast fisherExpr (nplus hz (fast_const 2)) hz (fisherBits_fast hw hp)
      (fisherPorts_fast hw hp)) hj

theorem fisherMap_print (hw : Fast W) (hp : Fast P) :
    BinaryPrinted (fun z => fisherMap (W z) (P z)) := by
  have hz := fisherPortWidth_fast hw hp
  have ht := fisherBits_fast hw hp
  refine ⟨nplus (fast_const 2) (exprFee_fast fisherExpr ht),?_,?_⟩
  · exact fisherRows_fast (hw.comp TMPair.unpair.fst) (hp.comp TMPair.unpair.fst)
  intro i _
  exact (exprPort_fast fisherExpr (nplus hz (fast_const 2)) hz ht
    (fisherPorts_fast hw hp) (fast_const 0)).comp TMPair.unpair.fst

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Wave
section

/-! # A single amplification pass and uniform circuit generator for the masked digit -/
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

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

open SmallReflectionTM (Sets)

abbrev fisherRoom (w p : ℕ) := kickRoom (fisherMap w p)
theorem fisherDataFit (w p : ℕ) : w+w+w < fisherRoom w p :=
  (show w+w+w < fisherPortWidth w p by unfold fisherPortWidth;omega).trans_le
    (Nat.le_add_right _ _)

abbrev fisherWork (N : ℕ) := 3+(N+1)

theorem fisherTrail (k N : ℕ) : 3+(trailing k N+1) ≤ fisherWork N := by
  unfold trailing fisherWork
  omega

def fisherMirror (h : k<N) : Circuit (N+(1+fisherWork N)) :=
  conjunction (trail_eq h).le (trail_eq h).le (fisherTrail _ _) (fisherTrail _ _)
    (blankTest (trailing k N)) (blankTest (trailing k N))

theorem fisherMirror_sets (h : k<N) : Sets (vacancy k N) (fisherMirror h) := by
  have ht := conjunction_sets (trail_eq h).le (trail_eq h).le (fisherTrail k N)
    (fisherTrail k N) (blank_flag (trailing k N)) (blank_flag (trailing k N))
  simpa only [trail_blank h,Bool.and_self,vacancy,fisherMirror] using ht

theorem fisherMirror_print (hk : Fast W) (hN : Fast L) (h : ∀ q, W q<L q) :
    Uniform parameters (fun q => L q+(1+fisherWork (L q))) (fun q => fisherMirror (h q)) := by
  have ht : Fast (fun q => trailing (W q) (L q)) :=
    nat_sub.comp ((nat_sub.comp (hN.pair hk)).pair (fast_const 1))
  have hs := uniform_reindex uniform_blankTest ht
  exact uniform_conjunction (A:=fun q => trailing (W q) (L q)+1)
    (B:=fun q => trailing (W q) (L q)+1) hs hs hk hk (succ_fast.comp ht)
    (succ_fast.comp ht) hN (nplus (fast_const 3) (nplus hN (fast_const 1)))
    (fun q => (trail_eq (h q)).le) (fun q => (trail_eq (h q)).le)
    (fun _ => fisherTrail _ _) (fun _ => fisherTrail _ _)

def fisherDraw (w p : ℕ) : Circuit (fisherRoom w p) :=
  widen (Nat.le_add_right _ _) (carry (w+w+w) (BinaryQFT.transform (p+1)))

def fisherWave (hw : 0<w) (p : ℕ) : Circuit (fisherRoom w p) :=
  widen (fisherDataFit w p).le (fisherLaunch hw w) ++
    fisherDraw w p ++ kick (fisherMap w p) ++ dagger (fisherDraw w p)

abbrev fisherScaleWidth (w p : ℕ) := fisherRoom w p + (1+fisherWork (fisherRoom w p))

def fisherScale (hw : 0<w) (p : ℕ) : Circuit (fisherScaleWidth w p) :=
  boost (fisherWave hw p) (fisherMirror (fisherDataFit w p))
    (fisherMirror ((Nat.le_add_right _ _).trans_lt (fisherDataFit w p))) 1

theorem fisherRoom_fast (hw : Fast W) (hp : Fast P) :
    Fast (fun z => fisherRoom (W z) (P z)) :=
  kickRoom_fast (fisherPortWidth_fast hw hp) (fisherMap_print hw hp)

theorem fisherWork_fast (hl : Fast L) : Fast (fun z => fisherWork (L z)) :=
  nplus (fast_const 3) (nplus hl (fast_const 1))

theorem fisherScaleWidth_fast (hw : Fast W) (hp : Fast P) :
    Fast (fun z => fisherScaleWidth (W z) (P z)) :=
  nplus (fisherRoom_fast hw hp) (nplus (fast_const 1) (fisherWork_fast (fisherRoom_fast hw hp)))

theorem fisherScale_print (hw : Fast W) (hp : Fast P) (h : ∀ z, 0<W z) :
    Uniform parameters (fun z => fisherScaleWidth (W z) (P z))
      (fun z => fisherScale (h z) (P z)) := by
  have ht := fisherRoom_fast hw hp
  have hh := nplus hw hw
  have ha := nplus hh hw
  have hu := widen_uniform (fisherLaunch_print hw h) ht (fun _ => (fisherDataFit _ _).le)
  have hd := widen_uniform (carry_uniform
    (uniform_reindex uniform_binary (nplus hp (fast_const 1))) ha) ht
      (fun _ => Nat.le_add_right _ _)
  have hk := kick_print (fisherPortWidth_fast hw hp) (fisherMap_print hw hp)
  have hs := TMAdjoint.uniform_append (TMAdjoint.uniform_append (TMAdjoint.uniform_append hu hd)
    hk) (TMAdjoint.uniform_dagger hd)
  exact uniform_boost ht (fisherWork_fast ht) hs
    (fisherMirror_print ha ht (fun _ => fisherDataFit _ _))
    (fisherMirror_print hh ht (fun _ => (Nat.le_add_right _ _).trans_lt (fisherDataFit _ _)))
    (fast_const 1) (fun _ => le_rfl)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Mask
section

/-! # MSB to LSB cumulative OR by three NAND gates per input bit -/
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

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

def fisherMask (x : Word w) : Word w := ⟨2^depth x - 1,by
  have h := Nat.pow_le_pow_right (n:=2) (by decide) (UniformDigitStart.depth_le x)
  have hp : 0<2^w := by positivity
  omega⟩

theorem fisherMask_val (x : Word w) : (fisherMask x).val+1 = 2^depth x :=
  Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by decide))

theorem fisherCode (x : Word w) : code (BitVec.ofFin x) = bits x := by
  funext i
  rfl

theorem fisherMask_bits (x : Word w) : bits (fisherMask x) = Fisher.widthFlag x := by
  funext i
  change (2^depth x - 1).testBit i.val = decide (2^i.val ≤ x.val)
  rw [Nat.testBit_two_pow_sub_one, depth]
  simp [Nat.lt_clog_iff_pow_lt (by decide : 1<2)]

theorem fisherHigh (x i : ℕ) :
    (x.testBit i || decide (2^(i+1) ≤ x)) = decide (2^i ≤ x) := by
  rw [pow_succ]
  by_cases h : 2^i ≤ x
  · by_cases e : 2^i *2 ≤ x
    · simp [h,e]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hz : 1 ≤ x/2^i := (Nat.le_div_iff_mul_le (by positivity)).2 (by simpa)
    have hu : x /2^i < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by rw [mul_comm];omega)
    simp [h,show x/2^i=1 by omega]
  · simp [h,Nat.testBit_eq_false_of_lt (Nat.lt_of_not_ge h),show ¬ 2^i *2 ≤ x by omega]

def fisherOr (n i : ℕ) (j : ℕ) :=
  if j=0 then nand i i else
    if j=1 then nand (n-1) (n-1) else nand n (n+1)

def fisherRows (w b : ℕ) :=
  concatAt 1 (fun _ => fixedStep false)
    (tile 3 (fun i => fisherOr (w+b+1+3*i) (w-(i+1))))

theorem fisherRows_safe (w b : ℕ) : Live (w+b) (1+3*w) (fisherRows w b) := by
  apply concat_safe
  · intro i hi
    simp [permitted,fixedStep]
  apply tile_safe
  intro i hi j hj
  unfold fisherOr
  split
  · simp [permitted,nand]
    omega
  split <;> simp [permitted,nand] <;> omega

theorem fisherOr_run {i : ℕ} (h : Runs n 3 (fisherOr n i) v) :
    v (n+2) = (v i || v (n-1)) := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  simp [valueAt,fisherOr,nand] at h0 h1 h2
  simp [h2,h1,h0]

theorem fisherRows_run {r : ℕ} (hr : r≤w)
    (hx : AtBits v 0 (code (BitVec.ofFin x)))
    (h : Runs (w+b) (1+3*w) (fisherRows w b) v) :
    v (w+b+3*r) = decide (2^(w-r) ≤ x.val) := by
  obtain ⟨h₀,h₁⟩ := concat_run h
  induction r with
  | zero =>
    have hh := h₀ 0 (by decide)
    simp [valueAt,fixedStep] at hh
    simp [Nat.not_le_of_lt x.isLt,hh]
  | succ r ih =>
    have e := fisherOr_run (tile_run h₁ r (by omega))
    rw [show w+b+3*(r+1) = w+b+1+3*r+2 by omega,e,
      show w+b+1+3*r-1 = w+b+3*r by omega, ih (by omega)]
    rw [fisherCode] at hx
    have hbit := hx (⟨w-(r+1),by omega⟩ : Fin w)
    simp only [Nat.zero_add,bits] at hbit
    rw [hbit,show w-r=w-(r+1)+1 by omega]
    exact fisherHigh _ _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Route
section

/-! # Clean reversible width mask insertion and deletion -/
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

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

def fisherLoad (hw : 0<w) (b : ℕ) : BinaryMap (w+b) (w+w+b) where
  count := 1+3*w
  rows := fisherRows w b
  out := joinAt (w+w) (joinAt w id (fun i => w+b+3*(w-i))) (fun i => w+i)
  pos := by omega
  safe := fisherRows_safe w b
  ready := by
    apply join_safe
    · apply join_safe
      · exact (seq_safe _).weaken (by omega)
      · intro i hi
        dsimp
        omega
    · exact (seq_at _ _).weaken (by omega)

def fisherDrop (hw : 0<w) (b : ℕ) : BinaryMap (w+w+b) (w+b) where
  count := 2
  rows := firstPair
  out := joinAt w id (fun i => w+w+i)
  pos := by omega
  safe := firstPair_safe _
  ready := join_safe ((seq_safe _).weaken (by omega)) ((seq_at _ _).weaken (by omega))

def fisherFilled (x : Word w) (y : Bits b) :=
  join (join (code (BitVec.ofFin x)) (code (BitVec.ofFin (fisherMask x)))) y

theorem fisherLoad_run (hw : 0<w) (x : Word w) (y : Bits b) :
    ComputesBits (fisherLoad hw b) (join (code (BitVec.ofFin x)) y) (fisherFilled x y) := by
  intro v hv hr
  obtain ⟨hx,hy⟩ := at_join.mp hv
  rw [Nat.zero_add] at hy
  refine Reads.joined ((reads_seq hx).joined ?_) (reads_at hy)
  rw [fisherCode,fisherMask_bits]
  intro i
  change v (w+b+3*(w-i.val)) = decide (2^i.val ≤ x.val)
  rw [fisherRows_run (b:=b) (by omega) hx hr,Nat.sub_sub_self (show i.val ≤ w from i.isLt.le)]

theorem fisherDrop_run (hw : 0<w) (x : Word w) (y : Bits b) :
    ComputesBits (fisherDrop hw b) (fisherFilled x y) (join (code (BitVec.ofFin x)) y) := by
  intro v hv hr
  obtain ⟨hx,hy⟩ := at_join.mp hv
  rw [Nat.zero_add] at hy
  exact Reads.joined (reads_seq (at_join.mp hx).1) (reads_at hy)

def fisherRouteWidth (w b : ℕ) := (w+b)+(w+w+b)+(1+3*w)+2+3
def fisherRoute (hw : 0<w) (b : ℕ) : Circuit (fisherRouteWidth w b) :=
  codec (fisherLoad hw b) (fisherDrop hw b)

theorem fisherRoute_run (hw : 0<w) (x : Word w) (y : Bits b) :
    run (fisherRoute hw b) (basisPad (fisherRouteWidth w b) (join (code (BitVec.ofFin x)) y)) =
    basisPad (fisherRouteWidth w b) (fisherFilled x y) := by
  rw [basisPad_eq (show w+b ≤ fisherRouteWidth w b by unfold fisherRouteWidth;omega),
    basisPad_eq (show w+w+b ≤ fisherRouteWidth w b by unfold fisherRouteWidth;omega)]
  exact codec_run (fisherLoad_run hw x y) (fisherDrop_run hw x y)

theorem fisherRoute_fee (hw : 0<w) (b : ℕ) :
    (fisherRoute hw b).length ≤ 12*((1+3*w)+2)+(w+b)+2*(w+w+b) :=
  codec_fee (fisherLoad hw b) (fisherDrop hw b)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Circuit
section

/-! # Uniform machine for the coherent bounded digit -/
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

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

theorem fisherRows_print (hw : Fast W) (hb : Fast L) :
    TableRows (fun q => fisherRows (W q) (L q)) := by
  intro i hi
  apply concat_fast (f:=fun _ _ => fixedStep false)
    (g:=fun q => tile 3 (fun j => fisherOr (W q+L q+1+3*j) (W q-(j+1))))
    (fast_const 1) (fun {_} _ => fast_const _) _ hi
  intro j hj
  apply tile_fast (f:=fun q i => fisherOr (W q+L q+1+3*i) (W q-(i+1))) (fast_const 3) hj
  intro a d ha hd
  have hn := nplus (nplus (nplus hw hb) (fast_const 1)) (nprod (fast_const 3) ha)
  have hu := nat_sub.comp (hw.pair (nplus ha (fast_const 1)))
  have ht := nat_sub.comp (hn.pair (fast_const 1))
  exact fast_if_eq (z:=0) hd (fast_nand hu hu) (fast_if_eq (z:=1) hd (fast_nand ht ht)
    (fast_nand hn (nplus hn (fast_const 1))))

theorem fisherLoad_print (hw : Fast W) (hb : Fast L) (h : ∀ q, 0<W q) :
    BinaryPrinted (fun q => fisherLoad (h q) (L q)) := by
  have ha := hw.comp TMPair.unpair.fst
  have hd := hb.comp TMPair.unpair.fst
  refine ⟨nplus (fast_const 1) (nprod (fast_const 3) hw),fisherRows_print ha hd,?_⟩
  exact joinAt_fast (nplus ha ha)
    (joinAt_fast ha (A:=fun _ => id) (B:=fun q i => W q.unpair.1 + L q.unpair.1+3*(W q.unpair.1-i))
      (fun {_} hi => hi) (fun {_} hi => nplus (nplus ha hd)
        (nprod (fast_const 3) (nat_sub.comp (ha.pair hi)))))
    (B:=fun q i => W q.unpair.1+i) (fun {_} hi => nplus ha hi)

theorem fisherDrop_print (hw : Fast W) (L : ℕ → ℕ) (h : ∀ q, 0<W q) :
    BinaryPrinted (fun q => fisherDrop (h q) (L q)) := by
  have ha := hw.comp TMPair.unpair.fst
  exact ⟨fast_const 2,firstPair_fast,joinAt_fast ha (A:=fun _ => id)
    (B:=fun q i => W q.unpair.1 + W q.unpair.1+i) (fun {_} hi => hi)
    (fun {_} hi => nplus (nplus ha ha) hi)⟩

theorem fisherRouteWidth_fast (hw : Fast W) (hb : Fast L) :
    Fast (fun q => fisherRouteWidth (W q) (L q)) :=
  nplus (nplus (nplus (nplus (nplus hw hb) (nplus (nplus hw hw) hb))
    (nplus (fast_const 1) (nprod (fast_const 3) hw))) (fast_const 2)) (fast_const 3)

theorem fisherRoute_print (hw : Fast W) (hb : Fast L) (h : ∀ q, 0<W q) :
    Uniform parameters (fun q => fisherRouteWidth (W q) (L q))
      (fun q => fisherRoute (h q) (L q)) :=
  codec_print (nplus hw hb) (nplus (nplus hw hw) hb) (fisherLoad_print hw hb h)
    (fisherDrop_print hw _ h)

def fisherPlaces (q : ℕ) := SmallCycleControl.bits q+3

def fisherDigitWidth (w q : ℕ) :=
  fisherRouteWidth w 0 + fisherScaleWidth w (fisherPlaces q) + fisherRouteWidth w w

theorem fisherDigitFit (w q : ℕ) : w+w ≤ fisherDigitWidth w q := by
  unfold fisherDigitWidth fisherRouteWidth
  omega

theorem fisherHeadFit (w q : ℕ) : fisherRouteWidth w 0 ≤ fisherDigitWidth w q :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
theorem fisherPeakFit (w q : ℕ) : fisherScaleWidth w (fisherPlaces q) ≤ fisherDigitWidth w q :=
  (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
theorem fisherTailFit (w q : ℕ) : fisherRouteWidth w w ≤ fisherDigitWidth w q :=
  Nat.le_add_left _ _

def fisherDigit (w q : ℕ) : Circuit (fisherDigitWidth w q) :=
  if h : 0<w then
    widen (fisherHeadFit w q) (fisherRoute h 0) ++
    widen (fisherPeakFit w q) (fisherScale h (fisherPlaces q)) ++
    dagger (widen (fisherTailFit w q) (fisherRoute h w))
  else []

theorem fisherPlaces_fast (hq : Fast Q) : Fast (fun z => fisherPlaces (Q z)) :=
  nplus (bits_small.binary.comp hq) (fast_const 3)

theorem fisherDigitWidth_fast (hw : Fast W) (hq : Fast Q) :
    Fast (fun z => fisherDigitWidth (W z) (Q z)) :=
  nplus (nplus (fisherRouteWidth_fast hw (fast_const 0))
    (fisherScaleWidth_fast hw (fisherPlaces_fast hq))) (fisherRouteWidth_fast hw hw)

theorem fisherDigit_print (hw : Fast W) (hq : Fast Q) (h : ∀ z, 0<W z) :
    Uniform parameters (fun z => fisherDigitWidth (W z) (Q z))
      (fun z => fisherDigit (W z) (Q z)) := by
  have hd := fisherDigitWidth_fast hw hq
  have h₁ := widen_uniform (fisherRoute_print hw (fast_const 0) h) hd (fun _ => fisherHeadFit _ _)
  have h₂ := widen_uniform (fisherScale_print hw (fisherPlaces_fast hq) h) hd (fun _ => fisherPeakFit _ _)
  have h₃ := widen_uniform (fisherRoute_print hw hw h) hd (fun _ => fisherTailFit _ _)
  simp only [fisherDigit,dif_pos (h _)]
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append h₁ h₂) (TMAdjoint.uniform_dagger h₃)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Draw
section

/-! # Exact action on threshold register and its adjoint -/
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

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

def fisherDrawCode (p : ℕ) : (Word p × Bool) ≃ Bits (p+1) :=
  Equiv.ofBijective (fun z => code (BitVec.ofFin z.1,z.2))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨t,c⟩ ⟨u,d⟩ h
      have he := BitCircuit.Encoding.inj h
      exact congrArg (fun z : BitVec p × Bool => (z.1.toFin,z.2)) he,
      by simp [Bits,Word,Nat.pow_succ]⟩)

theorem fisherDrawCode_value (t : Word p) (c : Bool) :
    fisherDrawCode p (t,c) = join (code (BitVec.ofFin t)) (fun _ : Fin 1 => c) := by
  change code (BitVec.ofFin t,c) = _
  rw [code_pair]
  rfl

theorem fisherFourier (x : Bits n) (p : ℕ) :
    run (carry n (BinaryQFT.transform (p+1))) (ket (join x (zeros (p+1)))) =
      drawScale (p+1) • ∑ z : Word p × Bool, ket (join x (fisherDrawCode p z)) := by
  let m := p+1
  have hk (y : Bits m) : run (BinaryQFT.transform m) (ket (zeros m)) y = drawScale m := by
    have h := BinaryQFT.transform_entry (zeros m) y
    rw [SmallErase.number_empty,Errors.kernel,Errors.phase] at h
    simp only [Nat.cast_zero,mul_zero,zero_mul,zero_div,Complex.exp_zero,one_div] at h
    exact h
  rw [Equiv.sum_comp (fisherDrawCode p) (fun y => ket (join x y)),
    ← draw_slot,carry,slot_run,← NandCompiler.expand (run (BinaryQFT.transform m) (ket (zeros m)))]
  simp only [map_sum,map_smul,hk,Finset.smul_sum,draw_slot]
  rfl

theorem fisherPortFit (w p : ℕ) : fisherPortWidth w p ≤ fisherRoom w p :=
  Nat.le_add_right _ _

theorem fisherDraw_run (u : Bits (w+w+w)) (p : ℕ) :
    run (fisherDraw w p) (basisPad (fisherRoom w p) u) =
      drawScale (p+1) • ∑ z : Word p × Bool, basisPad (fisherRoom w p)
        (join u (fisherDrawCode p z)) := by
  rw [fisherDraw,← basisPad_trailing _ (p+1),basisPad_eq (fisherPortFit w p),widen_run,
    fisherFourier]
  simp only [map_smul,map_sum,basisPad_eq (fisherPortFit w p)]

theorem fisherDraw_point (u : Bits (w+w+w)) (d : Word p × Bool) (z : Space (w+w+w)) :
    ⟪basisPad (fisherRoom w p) (join u (fisherDrawCode p d)),run (fisherDraw w p)
      (ReachPad (fisherDataFit w p).le z)⟫_ℂ = drawScale (p+1) * z u := by
  rw [← NandCompiler.expand z]
  simp only [map_sum,map_smul,inner_sum,inner_smul_right,← basisPad_eq,fisherDraw_run,
    basisPad_delta (fisherPortFit w p),join_eq,(fisherDrawCode p).injective.eq_iff]
  simp [ite_and,ket,mul_comm, Pi.single_apply]

theorem fisherKick (x f y : Word w) (t : Word p) (c : Bool) :
    run (kick (fisherMap w p)) (basisPad (fisherRoom w p) (fisherDeck x f y t c)) =
      (boolPhase (fisherBit x f y t c):ℂ) • basisPad (fisherRoom w p) (fisherDeck x f y t c) := by
  rw [basisPad_eq (fisherPortFit w p),ReachPad_add,NandCompiler.clean_ket]
  exact kick_run (fisherMap_run x f y t c)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Mean
section

/-! # Averaged signed phase and its exact action on the zero-work block -/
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

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

theorem fisherMean (x f y : Word w) (p : ℕ) :
    ((2:ℂ)^(p+1))⁻¹ * (∑ t : Word p, ∑ c : Bool, (boolPhase (fisherBit x f y t c):ℂ)) =
      if y≤x then (fisherRad x f (2^p):ℂ) else 0 := by
  by_cases hy : y≤x
  · rw [if_pos hy]
    have h (t : Word p) : ∑ c : Bool, (boolPhase (fisherBit x f y t c):ℂ) =
        2 * (if radicalTest (f.val+1) (4*(x.val+1)) (2^p) t.val then (1:ℂ) else 0) := by
      by_cases ht : radicalTest (f.val+1) (4*(x.val+1)) (2^p) t.val <;>
        norm_num [Fintype.sum_bool,boolPhase,fisherBit,hy,ht]
    unfold fisherRad radicalAverage
    simp only [h,← Finset.mul_sum,Complex.ofReal_div,Complex.ofReal_sum,
      Complex.ofReal_pow,Complex.ofReal_ofNat,Nat.cast_pow,Nat.cast_ofNat,Complex.ofReal_zero,Complex.ofReal_one,
      apply_ite Complex.ofReal]
    rw [pow_succ, Fin.sum_univ_eq_sum_range (fun t => if radicalTest (f.val+1) (4*(x.val+1)) (2^p) t then (1:ℂ) else 0)]
    field_simp
    <;> ring
  · simp [fisherBit,hy,boolPhase]

theorem fisherKick_entry (x f y : Word w) (t : Word p) (c : Bool)
    (z : Space (w+w+w)) :
    ⟪basisPad (fisherRoom w p) (fisherDeck x f y t c),run (kick (fisherMap w p))
      (run (fisherDraw w p) (ReachPad (fisherDataFit w p).le z))⟫_ℂ =
    (boolPhase (fisherBit x f y t c):ℂ) * (drawScale (p+1) *
      z (raw (code (BitVec.ofFin x)) (code (BitVec.ofFin f)) (code (BitVec.ofFin y)))) := by
  let b := basisPad (fisherRoom w p) (fisherDeck x f y t c)
  let U := run (kick (fisherMap w p))
  have hi : U.symm b = (boolPhase (fisherBit x f y t c):ℂ) • b := by
    apply U.injective
    rw [LinearIsometryEquiv.apply_symm_apply,map_smul,
      show U b = (boolPhase (fisherBit x f y t c):ℂ) • b from fisherKick x f y t c,smul_smul]
    cases fisherBit x f y t c <;> simp [boolPhase]
  change ⟪b,U _⟫_ℂ = _
  rw [← LinearIsometryEquiv.symm_symm U,← LinearIsometryEquiv.inner_map_eq_flip,hi,inner_smul_left]
  unfold b fisherDeck
  rw [← fisherDrawCode_value,fisherDraw_point,Complex.conj_ofReal]

theorem fisherBlock (x f y : Word w) (p : ℕ) (z : Space (w+w+w)) :
    let u := raw (code (BitVec.ofFin x)) (code (BitVec.ofFin f)) (code (BitVec.ofFin y))
    ⟪basisPad (fisherRoom w p) u,
      run (dagger (fisherDraw w p)) (run (kick (fisherMap w p))
        (run (fisherDraw w p) (ReachPad (fisherDataFit w p).le z)))⟫_ℂ =
    (if y≤x then (fisherRad x f (2^p):ℂ) else 0) * z u := by
  dsimp only
  rw [run_dagger,← LinearIsometryEquiv.inner_map_eq_flip,fisherDraw_run,
    Fintype.sum_prod_type,inner_smul_left,← fisherMean,← drawScale_sq]
  simp only [sum_inner,fisherDrawCode_value,← fisherDeck.eq_def,fisherKick_entry,← Finset.sum_mul,Complex.star_def]
  ring

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Entry
section

/-! # Exact forward and reverse matrix entries on the retained prefix -/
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

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

def fisherLabel (x f : Word w) : Bits (w+w) :=
  join (code (BitVec.ofFin x)) (code (BitVec.ofFin f))

def fisherKey (x : Word w) := fisherLabel x (fisherMask x)

theorem fisherLabel_surj (u : Bits (w+w)) : ∃ x f : Word w, fisherLabel x f = u := by
  obtain ⟨⟨a,f⟩,rfl⟩ := (sampleLabel_bijective w w).2 u
  obtain ⟨x,rfl⟩ := (UniformDigitPhase.bits_bijective w).2 a
  exact ⟨x,f,by simp [fisherLabel,fisherCode]⟩

theorem fisherEntry (hw : 0<w) (p : ℕ) (x f y : Word w) (a b : Bits w) :
    ⟪sampleTag (fisherRoom w p) (fisherLabel x f) y,run (fisherWave hw p)
      (basisPad (fisherRoom w p) (join a b))⟫_ℂ =
    (if y≤x then (fisherRad x f (2^p):ℂ) else 0) *
      (if code (BitVec.ofFin x) = a ∧ code (BitVec.ofFin f) = b ∧
          Allowed Finset.univ b (bits y) then
          (Real.sqrt 2:ℂ)⁻¹ ^ UniformDigitStart.count Finset.univ b else 0) := by
  rw [fisherWave,run_append,run_append,run_append,
    ← basisPad_trailing _ w,basisPad_eq (fisherDataFit w p).le,widen_run]
  let z := run (fisherLaunch hw w) (ket (raw a b (zeros w)))
  change ⟪basisPad (fisherRoom w p) (raw (code (BitVec.ofFin x))
      (code (BitVec.ofFin f)) (code (BitVec.ofFin y))),_⟫_ℂ = _
  erw [fisherBlock x f y p z]
  unfold z
  rw [fisherLaunch_run hw le_rfl,show fisherLow w w = Finset.univ by ext i;simp [fisherLow],
    fisherCode y]

def fisherRate (x : Word w) (p : ℕ) := fisherRad x (fisherMask x) (2^p) * scale x

theorem fisherAtKey (hw : 0<w) (p : ℕ) (x y : Word w) :
    ⟪sampleTag (fisherRoom w p) (fisherKey x) y,run (fisherWave hw p)
      (basisPad (fisherRoom w p) (fisherKey x))⟫_ℂ =
    if y≤x then (fisherRate x p:ℂ) else 0 := by
  unfold fisherKey
  erw [fisherEntry]
  by_cases h : y≤x
  · simp only [h,if_true,fisherCode (fisherMask x),fisherMask_bits,allowed_le h,count_flags,
      and_self,fisherRate,scale,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv]
  · simp only [if_neg h, zero_mul]

theorem fisherOffKey (hw : 0<w) (p : ℕ) (u v : Bits (w+w)) (y : Word w) (h : u≠v) :
    ⟪sampleTag (fisherRoom w p) u y,run (fisherWave hw p)
      (basisPad (fisherRoom w p) v)⟫_ℂ = 0 := by
  obtain ⟨x,f,rfl⟩ := fisherLabel_surj u
  obtain ⟨j,g,rfl⟩ := fisherLabel_surj v
  erw [fisherEntry,if_neg (show ¬ (code (BitVec.ofFin x) = code (BitVec.ofFin j) ∧
      code (BitVec.ofFin f) = code (BitVec.ofFin g) ∧
      Allowed Finset.univ (code (BitVec.ofFin g)) (bits y)) from
      fun e => h ((join_eq _ _ _ _).2 ⟨e.1,e.2.1⟩)),mul_zero]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Amplitude
section

/-! # Count, normalization and approximation for the bounded digit -/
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

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

abbrev FisherBelow (x : Word w) := {y : Word w // y ≤ x}

theorem fisherCard (x : Word w) : Fintype.card (FisherBelow x) = x.val+1 := by
  let e : FisherBelow x ≃ Fin (x.val+1) :=
    ⟨fun y => ⟨y.val.val,Nat.lt_succ_of_le y.property⟩,
     fun y => ⟨⟨y.val,y.isLt.trans_le x.isLt⟩,Nat.le_of_lt_succ y.isLt⟩,
     fun _ => rfl,fun _ => rfl⟩
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

def fisherAmplitude (x : Word w) (p : ℕ) :=
  Real.sqrt ((x.val:ℝ)+1) * fisherRate x p

theorem fisherAmpRate (x : Word w) (p : ℕ) :
    (fisherAmplitude x p:ℂ) * Coset.amp (FisherBelow x) = (fisherRate x p:ℂ) := by
  have hz : (Real.sqrt ((x.val:ℝ)+1):ℂ)≠0 := by exact_mod_cast (by positivity : Real.sqrt ((x.val:ℝ)+1)≠0)
  rw [fisherAmplitude,Complex.ofReal_mul,Coset.amp,fisherCard,Nat.cast_add,Nat.cast_one]
  field_simp

theorem fisherAmpCard (x : Word w) (p : ℕ) :
    Coset.amp (FisherBelow x) * Fintype.card (FisherBelow x) * (fisherRate x p:ℂ) =
      (fisherAmplitude x p:ℂ) := by
  have hz : (Real.sqrt ((x.val:ℝ)+1):ℂ)≠0 := by exact_mod_cast (by positivity : Real.sqrt ((x.val:ℝ)+1)≠0)
  have he : (Real.sqrt ((x.val:ℝ)+1):ℂ)^2 = (x.val:ℂ)+1 := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0≤(x.val:ℝ)+1)
  rw [fisherAmplitude,Complex.ofReal_mul,Coset.amp,fisherCard,Nat.cast_add,Nat.cast_one,
    Nat.cast_add,Nat.cast_one,← he]
  field_simp

theorem fisherAmplitude_error (x : Word w) (p : ℕ) :
    |fisherAmplitude x p - 1/2| ≤ ((2:ℝ)^p)⁻¹ := by
  let a := Real.sqrt ((x.val:ℝ)+1) * scale x
  let d := 4 * (x.val+1)
  let m := (fisherMask x).val+1
  let r := Real.sqrt ((m:ℝ)/d)
  have ha : 0≤a := mul_nonneg (Real.sqrt_nonneg _) (UniformDigitStart.scale_bound x).1
  have ha2 : a^2 = ((x.val:ℝ)+1) * scale x^2 := by
    unfold a
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hau : a ≤ 1 := by nlinarith [(UniformDigitStart.scale_bound x).2.1]
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hru : r ≤ 1 := by
    apply Real.sqrt_le_one.mpr
    apply div_le_one_of_le₀ _ (by positivity)
    have hb := UniformDigitStart.depth_bound x
    exact_mod_cast (show m ≤ d by unfold m d;rw [fisherMask_val];omega)
  have har : a*r = 1/2 := by
    have he : (a*r)^2 = (1/2:ℝ)^2 := by
      unfold r
      rw [mul_pow,ha2,UniformDigitStart.scale_sq,
        Real.sq_sqrt (by positivity)]
      unfold m d
      rw [fisherMask_val]
      push_cast
      field_simp
      <;> ring
    nlinarith [mul_nonneg ha hr]
  rw [show fisherAmplitude x p = a * radicalAverage m d (2^p) by
    unfold fisherAmplitude fisherRate fisherRad a m d;ring,
    ← har,← mul_sub,abs_mul,abs_of_nonneg ha]
  exact (mul_le_of_le_one_left (abs_nonneg _) hau).trans
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using radicalAverage_error m d (q:=2^p) (by positivity) hru)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Projection
section

/-! # Both zero-work projections and norm of the intended bounded preparation -/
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

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

def fisherGoal (N : ℕ) (x : Word w) :=
  Coset.amp (FisherBelow x) • ∑ y : FisherBelow x, sampleTag N (fisherKey x) y.val

theorem fisherGoal_norm (h : w+w+w ≤ N) (x : Word w) : ‖fisherGoal N x‖ = 1 := by
  have : Nonempty (FisherBelow x) := ⟨⟨x,le_rfl⟩⟩
  have hh : ⟪fisherGoal N x,fisherGoal N x⟫_ℂ = 1 := by
    rw [fisherGoal,inner_smul_left,inner_smul_right,Coset.amp_real,← mul_assoc]
    simp only [sum_inner,inner_sum,sampleTag_delta h,true_and,Subtype.val_inj]
    simp [Coset.amp_sq]
  rw [inner_self_eq_norm_sq_to_K] at hh
  have hh' : ‖fisherGoal N x‖^2 = 1 := by
    change (↑‖fisherGoal N x‖:ℂ)^2 = 1 at hh
    rw [← Complex.ofReal_pow] at hh
    simpa only [Complex.ofReal_re,Complex.one_re] using congrArg Complex.re hh
  nlinarith [norm_nonneg (fisherGoal N x)]

theorem fisherForward (hw : 0<w) (p : ℕ) (x : Word w) :
    tagProject (w+w+w) (fisherRoom w p)
      (run (fisherWave hw p) (basisPad (fisherRoom w p) (fisherKey x))) =
      (fisherAmplitude x p:ℂ) • fisherGoal (fisherRoom w p) x := by
  let g (i : Word w) : ℂ := if i≤x then (fisherRate x p:ℂ) else 0
  have hs : ∀ u : Bits (w+w), ∀ i : Word w,
      ⟪sampleTag (fisherRoom w p) u i,run (fisherWave hw p)
       (basisPad (fisherRoom w p) (fisherKey x))⟫_ℂ = if u=fisherKey x then g i else 0 := by
    intro u i
    by_cases h : u=fisherKey x
    · rw [if_pos h,h];exact fisherAtKey hw p x i
    · rw [if_neg h];exact fisherOffKey hw p u _ i h
  rw [tagProject_expansion (fisherDataFit w p).le _ _ g hs,fisherGoal,
    smul_smul,fisherAmpRate,Finset.smul_sum,
    ← Fintype.sum_subtype_add_sum_subtype (fun y => y≤x)]
  have he : ∀ y : FisherBelow x, g y.val = (fisherRate x p:ℂ) := fun y => if_pos y.property
  have hf : ∀ y : {r : Word w // ¬ r≤x}, g y.val = 0 := fun y => if_neg y.property
  simp only [he,hf,zero_smul,Finset.sum_const_zero,add_zero]

theorem fisherReverse (hw : 0<w) (p : ℕ) (x : Word w) :
    tagProject (w+w) (fisherRoom w p)
      ((run (fisherWave hw p)).symm (fisherGoal (fisherRoom w p) x)) =
      (fisherAmplitude x p:ℂ) • basisPad (fisherRoom w p) (fisherKey x) := by
  let N := fisherRoom w p
  let U := run (fisherWave hw p)
  let g (i : Word w) : ℂ := if i=fisherMask x then (fisherAmplitude x p:ℂ) else 0
  let a := code (BitVec.ofFin x)
  have hs : ∀ u : Bits w, ∀ i : Word w,
      ⟪sampleTag N u i,U.symm (fisherGoal N x)⟫_ℂ = if u=a then g i else 0 := by
    intro u i
    rw [← LinearIsometryEquiv.inner_map_eq_flip,
      ← inner_conj_symm,fisherGoal,inner_smul_left,Coset.amp_real,sum_inner]
    by_cases h : join u (code (BitVec.ofFin i)) = fisherKey x
    · have h' := (join_eq _ _ _ _).mp h
      obtain ⟨rfl,hi⟩ := h'
      obtain rfl := (codeFin_inj _ ) hi
      have hh (y : FisherBelow x) := fisherAtKey hw p x y.val
      simp only [U,N,sampleTag.eq_def] at *
      rw [h]
      simp only [hh, (fun y : FisherBelow x => show y.val ≤ x from y.property), if_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        ← mul_assoc,fisherAmpCard,Complex.conj_ofReal,g,a]
    · have hh (y : FisherBelow x) := fisherOffKey hw p _ _ y.val (Ne.symm h)
      have hh' : ¬ (u=a ∧ i=fisherMask x) :=
        fun e => h ((join_eq _ _ _ _).2 ⟨e.1,congrArg (fun z => code (BitVec.ofFin z)) e.2⟩)
      simp only [U,N,sampleTag.eq_def] at *
      simp only [hh,Finset.sum_const_zero,mul_zero,map_zero,g,← ite_and,if_neg hh']
  rw [tagProject_expansion ((Nat.le_add_right _ _).trans (fisherDataFit w p).le) _ _ g hs]
  simp [g,ite_smul,sampleTag,a,fisherKey,fisherLabel]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Proof
section

/-! # One amplification pass from a two-word source to a three-word target -/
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

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

open Real (sin)

theorem fisherWalk {U : UnitaryOn N} {z y : Space N} {δ : ℝ}
    (hz : tagProject n N z=z) (hy : tagProject m N y=y)
    (he : ‖tagProject m N (U z) - (sin (GridAmplification.angle 1):ℂ) • y‖ ≤ δ)
    (hf : ‖tagProject n N (U.symm y) - (sin (GridAmplification.angle 1):ℂ) • z‖ ≤ δ) :
    PointWalk U (SmallReflection.phase (vacancy m N) true)
      (SmallReflection.phase (vacancy n N) false) z y 1 δ := by
  set r := (sin (GridAmplification.angle 1):ℂ)
  constructor
  · rw [tagProject_mark,hy]
    module
  · rw [tagProject_reflect,hz]
    module
  · rw [tagProject_mark,show U z - (2:ℂ) • tagProject m N (U z) - (U z - (2*r) • y) =
      -(2:ℂ) • (tagProject m N (U z) - r • y) by module,
      norm_smul,norm_neg,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left he (by norm_num)
  · rw [tagProject_reflect,show (2:ℂ) • tagProject n N (U.symm y) - U.symm y -
      ((2*r) • z - U.symm y) = (2:ℂ) • (tagProject n N (U.symm y) - r • z) by module,
      norm_smul,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left hf (by norm_num)

theorem fisherError (x : Word w) (p : ℕ) {y : Space N} (hy : ‖y‖=1) :
    ‖(fisherAmplitude x p:ℂ) • y - (sin (GridAmplification.angle 1):ℂ) • y‖ ≤ ((2:ℝ)^p)⁻¹ := by
  have h : GridAmplification.angle 1 = Real.pi / 6 := by unfold GridAmplification.angle; norm_num
  rw [← sub_smul,norm_smul,h,Real.sin_pi_div_six,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,hy,mul_one]
  exact fisherAmplitude_error x p

theorem fisherWalk_proof (hw : 0<w) (p : ℕ) (x : Word w) :
    let N := fisherRoom w p
    PointWalk (run (fisherWave hw p)) (SmallReflection.phase (vacancy (w+w+w) N) true)
      (SmallReflection.phase (vacancy (w+w) N) false)
      (basisPad N (fisherKey x)) (fisherGoal N x) 1 (((2:ℝ)^p)⁻¹) := by
  apply fisherWalk
  · exact tagProject_fixed (code (BitVec.ofFin x)) (fisherMask x)
  · simp only [fisherGoal,map_smul,map_sum,tagProject_fixed]
  · rw [fisherForward]
    exact fisherError _ _ (fisherGoal_norm (fisherDataFit w p).le x)
  · rw [fisherReverse]
    exact fisherError _ _ (sampleTag_norm (code (BitVec.ofFin x)) (fisherMask x))

theorem fisherGoal_grow (h : w+w+w ≤ N) (x : Word w) (k : ℕ) :
    fisherGoal (N+k) x = clean N k (fisherGoal N x) := by
  simp only [fisherGoal,sampleTag,map_smul,map_sum,basisPad_grow h]

theorem fisherScale_run (hw : 0<w) (p : ℕ) (x : Word w) :
    ‖run (fisherScale hw p) (basisPad (fisherScaleWidth w p) (fisherKey x)) -
      fisherGoal (fisherScaleWidth w p) x‖ ≤ 8 * ((2:ℝ)^p)⁻¹ := by
  have h : w+w+w ≤ fisherRoom w p := (fisherDataFit w p).le
  unfold fisherScale fisherScaleWidth
  rw [basisPad_grow ((Nat.le_add_right _ _).trans h),
    fisherGoal_grow h,boost_run (fisherMirror_sets _) (fisherMirror_sets _),
    ← map_sub,LinearIsometry.norm_map]
  simpa only [Nat.cast_one,mul_one] using (fisherWalk_proof hw p x).amplify le_rfl

theorem fisherPlaces_error (hq : 0<q) :
    8 * ((2:ℝ)^fisherPlaces q)⁻¹ ≤ 1/(q:ℝ) := by
  have he : (q:ℝ) ≤ (2:ℝ)^(SmallCycleControl.bits q) := by exact_mod_cast (prefix_digits q).le
  have hp : (0:ℝ)<q := by exact_mod_cast hq
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) hp,fisherPlaces,pow_add]
  linarith

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Run
section

/-! # Complete norm error bound for the uniformly generated bounded digit -/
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

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

def fisherOutput (N : ℕ) (x : Word w) :=
  Coset.amp (FisherBelow x) • ∑ y : FisherBelow x,
    basisPad N (join (code (BitVec.ofFin x)) (code (BitVec.ofFin y.val)))

theorem fisherHead_run (hw : 0<w) (q : ℕ) (x : Word w) :
    run (widen (fisherHeadFit w q) (fisherRoute hw 0))
      (basisPad (fisherDigitWidth w q) (code (BitVec.ofFin x))) =
    basisPad (fisherDigitWidth w q) (fisherKey x) := by
  have h : w+w ≤ fisherRouteWidth w 0 := by unfold fisherRouteWidth;omega
  have hs := fisherRoute_run hw x (zeros 0)
  rw [fisherFilled,basisPad_trailing,basisPad_trailing] at hs
  exact widen_padded _ ((Nat.le_add_right _ _).trans h) h hs

theorem fisherTail_run (hw : 0<w) (q : ℕ) (x : Word w) :
    run (widen (fisherTailFit w q) (fisherRoute hw w)) (fisherOutput (fisherDigitWidth w q) x) =
    fisherGoal (fisherDigitWidth w q) x := by
  have h : w+w+w ≤ fisherRouteWidth w w := by unfold fisherRouteWidth;omega
  rw [fisherOutput,fisherGoal,map_smul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  exact widen_padded _ ((Nat.le_add_right _ _).trans h) h
    (fisherRoute_run hw x (code (BitVec.ofFin y.val)))

theorem fisherPeak_run (hw : 0<w) (hq : 0<q) (x : Word w) :
    ‖run (widen (fisherPeakFit w q) (fisherScale hw (fisherPlaces q)))
      (basisPad (fisherDigitWidth w q) (fisherKey x)) -
      fisherGoal (fisherDigitWidth w q) x‖ ≤ 1/(q:ℝ) := by
  let p := fisherPlaces q
  have h : w+w+w ≤ fisherScaleWidth w p :=
    (fisherDataFit w p).le.trans (Nat.le_add_right _ _)
  have ht : w+w ≤ fisherScaleWidth w p := (Nat.le_add_right _ _).trans h
  have hg : fisherGoal (fisherDigitWidth w q) x =
      ReachPad (fisherPeakFit w q) (fisherGoal (fisherScaleWidth w p) x) := by
    simp only [fisherGoal,sampleTag,map_smul,map_sum,basisPad_eq h,
      basisPad_eq (h.trans (fisherPeakFit w q)),ReachPad_comp]
  rw [hg,basisPad_eq (ht.trans (fisherPeakFit w q)),← ReachPad_comp ht (fisherPeakFit w q),← basisPad_eq,widen_run,
    ← map_sub,LinearIsometry.norm_map]
  exact (fisherScale_run hw p x).trans (fisherPlaces_error hq)

theorem fisherDigit_run (hw : 0<w) (hq : 0<q) (x : Word w) :
    ‖run (fisherDigit w q) (basisPad (fisherDigitWidth w q) (code (BitVec.ofFin x))) -
      Coset.amp {y : Word w // y ≤ x} • ∑ y : {y : Word w // y ≤ x},
        basisPad (fisherDigitWidth w q)
          (join (code (BitVec.ofFin x)) (code (BitVec.ofFin y.val)))‖ ≤ 1/(q:ℝ) := by
  let U := run (widen (fisherTailFit w q) (fisherRoute hw w))
  change ‖_ - fisherOutput (fisherDigitWidth w q) x‖ ≤ _
  rw [fisherDigit,dif_pos hw,run_append,run_dagger,run_append,fisherHead_run,← U.norm_map,map_sub]
  unfold U
  rw [LinearIsometryEquiv.apply_symm_apply,fisherTail_run]
  exact fisherPeak_run hw hq x

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Bound
section

/-! # Quadratic polylogarithmic gate and width bound -/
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

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

theorem fisherMirror_fee (h : k<N) :
    (fisherMirror h).length ≤ 28*N+39 := by
  rw [fisherMirror,conjunction_length,test_length]
  unfold trailing
  omega

theorem fisherDraw_fee (w p : ℕ) :
    (fisherDraw w p).length ≤ (p+1)^2+(p+1) := by
  rw [fisherDraw,widen_length,carry,place_length]
  exact BinaryQFT.transform_cost _

theorem fisherWave_fee (hw : 0<w) (p : ℕ) :
    (fisherWave hw p).length ≤ w+2*((p+1)^2+(p+1)) + 24*(fisherMap w p).count+5 := by
  rw [fisherWave,List.length_append,List.length_append,List.length_append,widen_length,
    fisherLaunch_length,dagger_cost]
  have hk := kick_cost (fisherMap w p)
  have hd := fisherDraw_fee w p
  omega

theorem fisherScale_fee (hw : 0<w) (p : ℕ) :
    (fisherScale hw p).length ≤
      3*(w+2*((p+1)^2+(p+1)) + 24*(fisherMap w p).count+5) +
      4*(28*fisherRoom w p+39)+2 := by
  apply (boost_cost (fisherWave_fee hw p) (fisherMirror_fee (fisherDataFit w p))
    (fisherMirror_fee ((Nat.le_add_right _ _).trans_lt (fisherDataFit w p))) 1).trans
  omega

theorem fisherMap_bound (w q : ℕ) :
    (fisherMap w (fisherPlaces q)).count ≤
      2 + 144*exprCap fisherExpr * (w+SmallCycleControl.bits q+1)^2 := by
  change 2+exprFee (fisherBits w (fisherPlaces q)) fisherExpr ≤ _
  have he : fisherBits w (fisherPlaces q)+1 ≤ 12*(w+SmallCycleControl.bits q+1) := by
    unfold fisherBits judgeWidth fisherPlaces
    omega
  apply Nat.add_le_add_left
  apply (expr_bound fisherExpr _).trans
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 2)).trans
  rw [mul_pow]
  exact le_of_eq (by rw [← Nat.mul_assoc,Nat.mul_comm (exprCap fisherExpr)];rfl)

theorem fisherDigit_rate (hw : 0<w) (q : ℕ) :
    fisherDigitWidth w q + (fisherDigit w q).length ≤
      (4000+30000*exprCap fisherExpr) * (w+SmallCycleControl.bits q+1)^2 := by
  have hs := fisherScale_fee hw (fisherPlaces q)
  have hu := fisherRoute_fee hw 0
  have hv := fisherRoute_fee hw w
  have hm := fisherMap_bound w q
  have h₁ : w+SmallCycleControl.bits q+1 ≤ (w+SmallCycleControl.bits q+1)^2 := by
    simpa using Nat.pow_le_pow_right (n:=w+SmallCycleControl.bits q+1) (by omega) (by decide : 1≤2)
  have h₂ : (fisherPlaces q+1)^2 ≤ 16*(w+SmallCycleControl.bits q+1)^2 := by
    have h : fisherPlaces q+1 ≤ 4*(w+SmallCycleControl.bits q+1) := by unfold fisherPlaces; omega
    exact (Nat.pow_le_pow_left h 2).trans (by rw [mul_pow];exact le_rfl)
  have ht : fisherPlaces q = SmallCycleControl.bits q+3 := rfl
  rw [fisherDigit,dif_pos hw,List.length_append,List.length_append,widen_length,widen_length,
    dagger_cost,widen_length,Nat.add_mul,Nat.mul_assoc 30000]
  rw [Nat.mul_assoc 144] at hm
  unfold fisherDigitWidth fisherRouteWidth fisherScaleWidth fisherWork fisherRoom kickRoom fisherPortWidth
  unfold fisherRoom kickRoom fisherPortWidth at hs
  unfold fisherRouteWidth at hu hv
  omega

theorem fisherDigit_bound :
    ∃ C p : ℕ, ∀ w q : ℕ, 0<w → fisherDigitWidth w q + (fisherDigit w q).length ≤
      C * (w+SmallCycleControl.bits q+1)^p :=
  ⟨4000+30000*exprCap fisherExpr,2,fun _ q hw => fisherDigit_rate hw q⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Order
section

/-! # Physical preparation of all padded list permutations -/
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
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

open Fisher (reflect permute)
open Coset (amp)

theorem cosetDigit_nonempty (hw : 0<w) (q : ℕ) : 0<(fisherDigit w q).length := by
  rw [fisherDigit,dif_pos hw,List.length_append,List.length_append,widen_length,
    fisherRoute,codec]
  erw [bridge_length _ (fisherDrop hw 0).pos]
  omega

def cosetAccuracy (w q : ℕ) := 2^w*q
abbrev cosetCellWidth (w q : ℕ) := fisherDigitWidth w (cosetAccuracy w q)
abbrev cosetTapeWidth (w q : ℕ) := cosetParallelWidth w (cosetCellWidth w q)
abbrev cosetFisherWidth (w q : ℕ) :=
  cosetReflectWidth w + cosetTapeWidth w q + fisherSparseWidth w

theorem cosetFisherEntry (w q : ℕ) : cosetReflectWidth w ≤ cosetFisherWidth w q :=
  (Nat.le_add_right ..).trans (Nat.le_add_right ..)
theorem cosetFisherTape (w q : ℕ) : cosetTapeWidth w q ≤ cosetFisherWidth w q :=
  (Nat.le_add_left ..).trans (Nat.le_add_right ..)
theorem cosetFisherExit (w q : ℕ) : fisherSparseWidth w ≤ cosetFisherWidth w q :=
  Nat.le_add_left ..
theorem cosetFisherFit (w q : ℕ) : 2^w*w+2^w*w ≤ cosetFisherWidth w q :=
  (fisherSparse_fit w).trans (cosetFisherExit w q)

def cosetTape (w q : ℕ) : Circuit (cosetTapeWidth w q) :=
  cosetParallel (fisherDigitFit w (cosetAccuracy w q)) (fisherDigit w (cosetAccuracy w q)) (2^w)
def cosetFisher (hw : 0<w) (q : ℕ) : Circuit (cosetFisherWidth w q) :=
  widen (cosetFisherEntry w q) (cosetReflect hw) ++
  widen (cosetFisherTape w q) (cosetTape w q) ++
  widen (cosetFisherExit w q) (fisherSparse w)

theorem cosetTape_run (hw : 0<w) (hq : 0<q) (x : Fisher.Vec w) :
    ‖run (cosetTape w q) (basisPad (cosetTapeWidth w q) (cosetVector x)) -
      cosetPartial (cosetCellWidth w q) x (2^w)‖ ≤ 1/(q:ℝ) := by
  have ha : 0<cosetAccuracy w q := by unfold cosetAccuracy;positivity
  have hu : CosetDigitAction w (cosetAccuracy w q) (fisherDigit w (cosetAccuracy w q)) :=
    fisherDigit_run hw ha
  refine (cosetParallel_run (fisherDigitFit w (cosetAccuracy w q)) hu x le_rfl).trans_eq ?_
  unfold cosetAccuracy
  rw [Nat.cast_mul]
  field_simp

theorem cosetTape_widen (hw : 0<w) (hq : 0<q) (x : Fisher.Vec w) :
    ‖run (widen (cosetFisherTape w q) (cosetTape w q))
        (basisPad (cosetFisherWidth w q) (cosetVector x)) -
      ReachPad (cosetFisherTape w q) (cosetPartial (cosetCellWidth w q) x (2^w))‖ ≤
      1/(q:ℝ) := by
  have ht : 2^w*w ≤ cosetTapeWidth w q := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  rw [basisPad_eq (ht.trans (cosetFisherTape w q)),← ReachPad_comp ht (cosetFisherTape w q),
    ← basisPad_eq,widen_run,← map_sub,LinearIsometry.norm_map]
  exact cosetTape_run hw hq x

theorem cosetFisher_exact (hw : 0<w) (q : ℕ) (s : Fisher.Labels w) :
    run (widen (cosetFisherExit w q) (fisherSparse w))
      (ReachPad (cosetFisherTape w q)
        (cosetPartial (cosetCellWidth w q) (reflect s.val) (2^w))) =
      cosetOrderTarget (cosetFisherWidth w q) s := by
  let E := (cosetAllChoices s).trans (permute s.val s.property)
  have ht : 2^w*w+2^w*w ≤ cosetTapeWidth w q := Nat.le_add_right ..
  rw [cosetPartial,cosetOrderTarget,cosetAmp_eq E,← Equiv.sum_comp E,map_smul,map_sum,map_smul,map_sum]
  apply congrArg (_ • ·)
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [basisPad_eq ht,ReachPad_comp,← basisPad_eq]
  exact widen_padded _ (fisherSparse_fit w) (fisherSparse_fit w)
    (fisherSparse_run hw s (cosetAllChoices s y))

theorem cosetFisher_run (hw : 0<w) (hq : 0<q) (s : Fisher.Labels w) :
    ‖run (cosetFisher hw q) (basisPad (cosetFisherWidth w q) (cosetVector s.val)) -
      cosetOrderTarget (cosetFisherWidth w q) s‖ ≤ 1/(q:ℝ) := by
  have he := widen_padded (cosetFisherEntry w q) (cosetReflectFit w) (cosetReflectFit w)
    (cosetReflect_run hw s)
  rw [cosetFisher,run_append,run_append,he,← cosetFisher_exact hw q s,← map_sub,
    LinearIsometryEquiv.norm_map]
  exact cosetTape_widen hw hq (reflect s.val)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Order TM
section

/-! # Binary-uniform list permutations from independently prepared distances -/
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
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

theorem cosetAccuracy_fast (hw : A2TM.Small f) (hq : Fast g) :
    Fast (fun j => cosetAccuracy (f j) (g j)) :=
  nprod (A2TMSqrt.power hw) hq

theorem cosetTapeWidth_fast (hw : A2TM.Small f) (hq : Fast g) :
    Fast (fun j => cosetTapeWidth (f j) (g j)) :=
  cosetParallelWidth_fast hw.binary (A2TMSqrt.power hw)
    (fisherDigitWidth_fast hw.binary (cosetAccuracy_fast hw hq))

theorem cosetFisherWidth_fast (hw : A2TM.Small f) (hq : Fast g) :
    Fast (fun j => cosetFisherWidth (f j) (g j)) :=
  nplus (nplus (cosetReflectWidth_fast hw.binary (A2TMSqrt.power hw))
    (cosetTapeWidth_fast hw hq)) (fisherSparseWidth_fast hw)

theorem cosetTape_print (hw : A2TM.Small f) (hq : Fast g) (hp : ∀ j, 0<f j) :
    Uniform parameters (fun j => cosetTapeWidth (f j) (g j))
      (fun j => cosetTape (f j) (g j)) := by
  have ha := cosetAccuracy_fast hw hq
  have hu := TMPair.unpair.fst
  exact cosetParallel_print (U:=fun j => fisherDigit (f j) (cosetAccuracy (f j) (g j)))
    hw.binary (A2TMSqrt.power hw) (fisherDigitWidth_fast hw.binary ha)
    (fun _ => fisherDigitFit _ _) (fun j => cosetDigit_nonempty (hp j) _)
    (fisherDigit_print (hw.binary.comp hu) (ha.comp hu) (fun j => hp j.unpair.1))

theorem cosetFisher_print (hw : A2TM.Small f) (hq : Fast g) (hp : ∀ j, 0<f j) :
    Uniform parameters (fun j => cosetFisherWidth (f j) (g j))
      (fun j => cosetFisher (hp j) (g j)) := by
  have hm := cosetFisherWidth_fast hw hq
  have ha := widen_uniform (cosetReflect_print hw.binary (A2TMSqrt.power hw) hp) hm
    (fun _ => cosetFisherEntry _ _)
  have hb := widen_uniform (cosetTape_print hw hq hp) hm (fun _ => cosetFisherTape _ _)
  have hc := widen_uniform (fisherSparse_print hw hp) hm (fun _ => cosetFisherExit _ _)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append ha hb) hc

abbrev cosetOrderWidth (n q : ℕ) := cosetFisherWidth (bits n) q

theorem cosetOrderFit (n q : ℕ) : cosetVectorWidth n+cosetVectorWidth n ≤ cosetOrderWidth n q :=
  cosetFisherFit _ _

theorem cosetOrderPos (hn : 2≤n) : 0<bits n := Nat.clog_pos (by decide) hn

def cosetOrder (n q : ℕ) : Circuit (cosetOrderWidth n q) :=
  if h : 2≤n then cosetFisher (cosetOrderPos h) q else []

theorem cosetOrder_run (hn : 2≤n) (hq : 0<q) : CosetOrderAction n q (cosetOrder n q) := by
  rw [cosetOrder,dif_pos hn]
  exact cosetFisher_run (cosetOrderPos hn) hq

theorem cosetOrderWidth_fast (hn : Fast f) (hq : Fast g) :
    Fast (fun j => cosetOrderWidth (f j) (g j)) :=
  cosetFisherWidth_fast (small_index.comp hn) hq

theorem cosetOrder_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) :
    Uniform parameters (fun j => cosetOrderWidth (f j) (g j))
      (fun j => cosetOrder (f j) (g j)) := by
  have he : (fun j => cosetOrder (f j) (g j)) =
      (fun j => cosetFisher (cosetOrderPos (hn j)) (g j)) :=
    funext fun j => dif_pos (hn j)
  rw [he]
  exact cosetFisher_print (small_index.comp hf) hg (fun j => cosetOrderPos (hn j))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Order Bound
section

/-! # Quadratic accuracy dependence and fifth-power address overhead -/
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
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

local notation "L" => SmallCycleControl.bits

theorem cosetAccuracy_bits (w q : ℕ) : L (cosetAccuracy w q) ≤ w+L q := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
  have ht : q+1 ≤ 2^L q := Nat.le_pow_clog (by decide : 1<2) _
  rw [cosetAccuracy,pow_add]
  exact (show 2^w*q+1 ≤ 2^w*(q+1) by
    rw [Nat.mul_succ]
    have : 0<2^w := by positivity
    omega).trans
    (Nat.mul_le_mul_left _ ht)

theorem cosetCell_bound (hw : 0<w) (q : ℕ) :
    cosetCellWidth w q + (fisherDigit w (cosetAccuracy w q)).length ≤ 40336000*(w+L q+1)^2 := by
  have ha : exprCap fisherExpr = 336 := rfl
  have hb : w+L (cosetAccuracy w q)+1 ≤ 2*(w+L q+1) := by
    have := cosetAccuracy_bits w q
    omega
  have hc := fisherDigit_rate hw (cosetAccuracy w q)
  rw [ha] at hc
  exact hc.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2)).trans_eq (by ring))

theorem cosetFisher_bound (hw : 0<w) (q : ℕ) :
    cosetFisherWidth w q + (cosetFisher hw q).length ≤
      40500000*2^w*((w+1)^5 + (w+L q+1)^2) := by
  have ha := cosetReflect_bound hw
  have hb := Nat.mul_le_mul_left (2^w) (cosetCell_bound hw q)
  obtain ⟨hc,hd⟩ := fisherSparse_bound hw
  have he := Nat.le_mul_of_pos_left (cosetCellWidth w q) (by positivity : 0<2^w)
  have hf := Nat.mul_le_mul_left (2^w) (Nat.le_self_pow (by decide : 5≠0) (w+1))
  have hg : 2^w*w ≤ 2^w*(w+1) := Nat.mul_le_mul_left _ (by omega)
  rw [cosetFisher,List.length_append,List.length_append,widen_length,widen_length,widen_length,
    cosetTape,cosetParallel_length]
  unfold cosetFisherWidth cosetTapeWidth cosetParallelWidth
  rw [Nat.mul_add,Nat.mul_left_comm (2^w) 40336000] at hb
  rw [Nat.mul_add]
  simp only [Nat.mul_assoc] at ha hb hc hd ⊢
  omega

def cosetOrderScale (n q : ℕ) := n*((L n+1)^5 + (L n+L q+1)^2)

theorem cosetOrder_bound (hn : 2≤n) (q : ℕ) :
    cosetOrderWidth n q + (cosetOrder n q).length ≤ 81000000*cosetOrderScale n q := by
  rw [cosetOrder,dif_pos hn]
  have hw : bits n ≤ L n := Nat.clog_mono_right 2 (Nat.le_succ n)
  have hp : 2^bits n ≤ 2*n := Fisher.padded_power hn
  have ht := Nat.add_le_add (Nat.pow_le_pow_left (Nat.add_le_add_right hw 1) 5)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right hw (L q)) 1) 2)
  exact (cosetFisher_bound (cosetOrderPos hn) q).trans
    ((Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) ht).trans_eq (by unfold cosetOrderScale;ring))

def cosetFrontScale (n d q : ℕ) := n*(L d+L n+1)*(L n+L q+1)^4

theorem cosetFront_scales (n d q : ℕ) :
    cosetOrderScale n q ≤ 2*cosetFrontScale n d q ∧ packetInScale n d ≤ cosetFrontScale n d q := by
  have ha : L n+1 ≤ L n+L q+1 := by omega
  have hb : (L n+L q+1)^2 ≤ (L n+L q+1)^4 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  have hc : (L n+1)^2 ≤ (L n+L q+1)^4 := (Nat.pow_le_pow_left ha 2).trans hb
  have he : (L n+1)^5 ≤ (L d+L n+1)*(L n+L q+1)^4 := by
    rw [pow_succ']
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left ha 4)
  have hf : (L n+L q+1)^2 ≤ (L d+L n+1)*(L n+L q+1)^4 :=
    hb.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  refine ⟨?_,Nat.mul_le_mul_left _ hc⟩
  unfold cosetOrderScale cosetFrontScale
  rw [two_mul,Nat.mul_assoc n,← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add he hf)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front
section

/-! # Uniform physical Schur front end in explicit register order -/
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
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

open GateBounds (load)
open SchurBack (UnitInput)

/-- Physical width of the input-to-coset circuit with precision parameter q. -/
abbrev cosetFrontWidth (n d q : ℕ) := cosetCoreWidth n d (cosetOrderWidth n q)

theorem cosetFrontIn (n d q : ℕ) : SchurCode.wires n d ≤ cosetFrontWidth n d q :=
  cosetCoreIn _ _ _

theorem cosetFrontOut (n d q : ℕ) : packedMiddleWidth n d ≤ cosetFrontWidth n d q :=
  cosetCoreOut _ _ _

/-- The spectator and permutation both use increasing physical address order. -/
def cosetFront (n d q : ℕ) : Circuit (cosetFrontWidth n d q) :=
  if h : 2≤n ∧ 2≤d then cosetCore h.1 h.2 (cosetOrder n q) else []

theorem cosetFront_eq (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    cosetFront n d q = cosetCore hn hd (cosetOrder n q) := by
  rw [cosetFront,dif_pos (And.intro hn hd)]

theorem cosetFront_run (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (a : UnitInput n d) :
    ‖run (cosetFront n d q) (ReachPad (cosetFrontIn n d q)
      (load (SchurCode.code n d).input a.val)) -
      ReachPad (cosetFrontOut n d q) (packedMiddleInput a)‖ ≤ 1/(q:ℝ) := by
  rw [cosetFront_eq hn hd]
  exact cosetCore_run hn hd (cosetOrderFit n q) (cosetOrder_run hn hq) a

theorem cosetFront_reverse (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (a : UnitInput n d) :
    ‖run (dagger (cosetFront n d q)) (ReachPad (cosetFrontOut n d q) (packedMiddleInput a)) -
      ReachPad (cosetFrontIn n d q) (load (SchurCode.code n d).input a.val)‖ ≤ 1/(q:ℝ) := by
  rw [run_dagger,← (run (cosetFront n d q)).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact cosetFront_run hn hd hq a

theorem cosetFrontWidth_fast (hf : Fast f) (hg : Fast g) (hh : Fast h) :
    Fast (fun j => cosetFrontWidth (f j) (g j) (h j)) :=
  cosetCoreWidth_fast hf hg (cosetOrderWidth_fast hf hh)

theorem cosetFront_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    Uniform parameters (fun j => cosetFrontWidth (f j) (g j) (h j))
      (fun j => cosetFront (f j) (g j) (h j)) := by
  have he : (fun j => cosetFront (f j) (g j) (h j)) =
      (fun j => cosetCore (hn j) (hd j) (cosetOrder (f j) (h j))) :=
    funext fun j => cosetFront_eq (hn j) (hd j) (h j)
  rw [he]
  exact cosetCore_print hf hg (cosetOrderWidth_fast hf hh) hn hd (cosetOrder_print hf hh hn)

theorem cosetFront_uniform (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) (_hq : ∀ j, 0<h j) :
    Uniform parameters (fun j => cosetFrontWidth (f j) (g j) (h j))
      (fun j => cosetFront (f j) (g j) (h j)) :=
  cosetFront_print hf hg hh hn hd

theorem cosetFront_reverse_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    Uniform parameters (fun j => cosetFrontWidth (f j) (g j) (h j))
      (fun j => dagger (cosetFront (f j) (g j) (h j))) :=
  TMAdjoint.uniform_dagger (cosetFront_print hf hg hh hn hd)

theorem cosetFront_additive (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    cosetFrontWidth n d q + (cosetFront n d q).length ≤
      6200*packetInScale n d + 81000000*cosetOrderScale n q := by
  rw [cosetFront_eq hn hd]
  unfold cosetFrontWidth
  have ha := cosetOrder_bound hn q
  obtain ⟨hb,hc⟩ := cosetCore_bound hn hd (cosetOrder n q)
  omega

theorem cosetFront_bound (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    (cosetFront n d q).length ≤ 163000000*cosetFrontScale n d q ∧
    cosetFrontWidth n d q ≤ 163000000*cosetFrontScale n d q := by
  obtain ⟨ha,hb⟩ := cosetFront_scales n d q
  have hc := cosetFront_additive hn hd q
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Cut
section

/-! # Coherent word layout and record selection under a quantum length -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}

abbrev pvSourceSpan (n d : ℕ) := bits (n+1)+digitLength n d
abbrev pvInputSpan (n d : ℕ) := bits (n+1)+SchurCode.wires n (d+n)

def pvWord (hd : 2≤d) (k : Fin (n+1)) (x : Word k.val d) : Bits (pvSourceSpan n d) :=
  join (code k) (code (Packed.mk (zeroWord hd k x)))

def pvPadded (k : Fin (n+1)) (x : Word k.val d) : Bits (pvInputSpan n d) :=
  join (code k) ((SchurCode.code n (d+n)).input (CosetPad.pad (Nat.le_of_lt_succ k.isLt) x))

def pvSource (hd : 2≤d) (a : VariableInput n d) : Space (pvSourceSpan n d) :=
  ∑ k, ∑ x, a.val k x • ket (pvWord hd k x)

def pvPaddedInput (a : VariableInput n d) : Space (pvInputSpan n d) :=
  ∑ k, ∑ x, a.val k x • ket (pvPadded k x)

def pvFullFrame (k : Fin (n+1)) (μ : Sorted k d) (g : Perm k.val) : Bits (pvSpan n d) :=
  join (code k) (cosetRecord (CosetPad.sorted (Nat.le_of_lt_succ k.isLt) μ)
    (CosetPad.perm (Nat.le_of_lt_succ k.isLt) g))

def pvFullImages (a : VariableInput n d) : Space (pvSpan n d) :=
  ∑ k : Fin (n+1), ∑ μ : Sorted k d, ∑ g : Perm k.val, Coset.fullJ (a.val k) μ g •
    ket (pvFullFrame k μ g)

def pvCutFee (n d : ℕ) := 2+((1+7*bits (n+1))+4*bits d)

def pvCut (hd : 2≤d) (hn : bits (n+1) ≤ m) (i c : ℕ) (hx : Accepts (m+2) (bits d) X) :
    BinaryMap m (bits d) where
  count := pvCutFee n d
  rows := concatAt 2 firstPair (concatAt (1+7*bits (n+1)) (compareRows (m+2) (fixedWord m i) id)
    (moveRows (m+2+(1+7*bits (n+1))) (m+2+7*bits (n+1)) X (fixedWord m c)))
  out := moved (m+2+(1+7*bits (n+1)))
  pos := Nat.clog_pos (by decide) hd
  safe := concat_safe (firstPair_safe _)
    (concat_safe (compare_safe (fixedWord_safe m i _)
      ((seq_safe _).weaken (hn.trans (Nat.le_add_right _ _))))
      (move_safe (hx.weaken (Nat.le_add_right _ _))
        ((fixedWord_safe _ _ _).weaken (Nat.le_add_right _ _)) (by omega)))
  ready := by
    unfold pvCutFee
    rw [← Nat.add_assoc,← Nat.add_assoc]
    exact moved_before _ _

theorem pvCut_run (hd : 2≤d) (hn : bits (n+1) ≤ m) (hi : i ≤ n)
    (hx : Accepts (m+2) (bits d) X) (x : Bits m) (y : Fin d) (k : Fin (n+1))
    (hk : ∀ v, AtBits v 0 x → Reads v id (code k))
    (ha : i < k.val → ∀ v, AtBits v 0 x → FixedPair v m → Encodes v (bits d) X y.val)
    (hb : k.val ≤ i → c = y.val) :
    ComputesBits (pvCut hd hn i c hx) x (code y) := by
  intro v hv hr
  obtain ⟨hz,h⟩ := concat_run hr
  obtain ⟨he,hm⟩ := concat_run h
  have hf := firstPair_run hz
  have hu := compare_result he (fixedWord_run hf i _) ((reads_word (fin_numbered k)).mp (hk v hv))
    (hi.trans_lt (LabelConversion.fits n)) (narrow_bound k)
  apply (reads_word (fin_numbered y)).mpr
  intro j hj
  change v (moved (m+2+(1+7*bits (n+1))) j) = _
  rw [move_action hm _ hj,hu]
  by_cases hs : i < k.val
  · rw [decide_eq_true hs,if_pos rfl]
    exact ha hs v hv hf j hj
  · rw [decide_eq_false hs,if_neg (by decide)]
    exact (fixedWord_run hf c (bits d) j hj).trans
      (congrArg (fun z : ℕ => z.testBit j) (hb (not_lt.mp hs)))

theorem pvCutFee_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => pvCutFee (f q) (g q)) :=
  nplus (fast_const 2) (nplus (nplus (fast_const 1)
    (nprod (fast_const 7) (digit_function_fast.comp hf))) (nprod (fast_const 4) (index_fast.comp hg)))

theorem pvCut_print (hf : Fast f) (hg : Fast g) (hl : Fast l) (hi : Fast e) (hc : Fast h)
    (hd : ∀ q, 2≤g q) (hn : ∀ q, bits (f q+1)≤l q)
    (hx : ∀ q, Accepts (l q+2) (bits (g q)) (T q))
    (ht : TableBits (fun q : ℕ => T q.unpair.1)) :
    BinaryPrinted (fun q => pvCut (hd q) (hn q) (e q) (h q) (hx q)) := by
  have hm := hl.comp TMPair.unpair.fst
  have hb := nplus hm (fast_const 2)
  have hw := nprod (fast_const 7) ((digit_function_fast.comp hf).comp TMPair.unpair.fst)
  have hu := nplus (fast_const 1) hw
  have ha := nplus hb hu
  refine ⟨pvCutFee_fast hf hg,?_,?_⟩
  · intro j hj
    have hs : TableBits (fun _ : ℕ => id) := fun {_} h => h
    exact concat_fast (fast_const 2) firstPair_fast
      (fun {_} hy => concat_fast hu
        (compare_fast hb (fixedWord_fast hm (hi.comp TMPair.unpair.fst)) hs)
        (move_fast ha (nplus hb hw) ht (fixedWord_fast hm (hc.comp TMPair.unpair.fst))) hy) hj
  · intro j hj
    exact moved_fast ha hj

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Address
section

/-! # Uniform address resize and ordered letter replacement -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}

def pvAddress (m z a i j : ℕ) := if j<a then min (wordAt z a i j) m else m

theorem pvAddress_safe (m z a i w : ℕ) : Accepts (m+2) w (pvAddress m z a i) := by
  intro j hj
  unfold pvAddress
  split <;> omega

theorem pvAddress_run {x : Word t d} (hx : AtBits v z (code (Packed.mk x))) (i : Fin t)
    (h : z+t*bits d ≤ m) (hz : FixedPair v m) (w : ℕ) :
    Encodes v w (pvAddress m z (bits d) i.val) (x i).val := by
  have he : Encodes v (bits d) (wordAt z (bits d) i.val) (x i).val :=
    (reads_word (fin_numbered (x i))).mp (reads_packed_at hx i)
  intro j hj
  unfold pvAddress
  by_cases hj' : j < bits d
  · rw [if_pos hj',min_eq_left ((wordAt_inside z i j hj').2.trans_le h).le]
    exact he j hj'
  rw [if_neg hj',hz.1,Nat.testBit_lt_two_pow ((x i).isLt.trans_le
    ((Nat.le_pow_clog (by decide : 1<2) d).trans (Nat.pow_le_pow_right (by decide) (not_lt.mp hj'))))]

theorem pvAddress_fast (hm : Fast l) (hz : Fast f) (ha : Fast g) (hi : Fast e) :
    TableBits (fun q => pvAddress (l q) (f q) (g q) (e q)) := by
  intro j hj
  exact A2TM.choose (p:=fun q => j q < g q) (nat_lt.comp (hj.pair ha))
    (min_binary (wordAt_fast hz ha hi hj) hm) hm

theorem pvSourceSpan_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => pvSourceSpan (f q) (g q)) :=
  nplus (digit_function_fast.comp hf) (digitLength_fast hf hg)

theorem pvHead_pos (hn : 2≤n) : 0<bits (n+1) := Nat.clog_pos (by decide) (by omega)

def pvSuffix (fill : Bool) (d i : ℕ) := if fill then d+i else 0

theorem pvSuffix_fast (fill : Bool) (hg : Fast g) (he : Fast e) :
    Fast (fun q => pvSuffix fill (g q) (e q)) := by
  cases fill
  · exact fast_const 0
  · exact nplus hg he

def pvLetter (n d : ℕ) (hb : 2≤b) (fill : Bool) (i : ℕ) :
    BinaryMap (pvSourceSpan n d) (bits b) :=
  pvCut hb (Nat.le_add_right (bits (n+1)) _) i (pvSuffix fill d i)
    (pvAddress_safe _ (bits (n+1)) (bits d) i _)

def pvRewrite (hn : 2≤n) (d : ℕ) (hb : 2≤b) (fill : Bool) :
    BinaryMap (pvSourceSpan n d) (pvSourceSpan n b) :=
  (BinaryMap.fst (pvHead_pos hn) (digitLength n d)).pair
    (BinaryMap.tab (pvLetter n d hb fill) (pvCutFee n b) (fun _ => le_rfl) (by omega : 0<n))

theorem pvRewrite_run (hn : 2≤n) (hb : 2≤b) (fill : Bool) (k : Fin (n+1))
    (x : Word n d) (y : Word n b)
    (h₁ : ∀ i : Fin n, i.val < k.val → (x i).val = (y i).val)
    (h₂ : ∀ i : Fin n, k.val ≤ i.val → pvSuffix fill d i.val = (y i).val) :
    ComputesBits (pvRewrite hn d hb fill) (join (code k) (code (Packed.mk x)))
      (join (code k) (code (Packed.mk y))) := by
  apply (ComputesBits.fst (pvHead_pos hn) _ _).pair
  apply ComputesBits.tab (Z:=fun i => code (y i))
  intro i
  refine pvCut_run hb _ i.isLt.le _ _ _ k (fun _ hv => reads_seq (at_join.mp hv).1)
    (fun hi v hv hz => ?_) (h₂ i)
  rw [← h₁ i hi]
  have ht := (at_join.mp hv).2
  rw [zero_add] at ht
  exact pvAddress_run ht i le_rfl hz _

theorem pvRewrite_count (hn : 2≤n) (d : ℕ) (hb : 2≤b) (fill : Bool) :
    (pvRewrite hn d hb fill).count = pvCutFee n b*n := by
  change 0+pvCutFee n b*n = _
  rw [zero_add]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Insert
section

/-! # Uniform insertion and removal of the suffix of distinct alphabet letters -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}

theorem pvLetter_print (hf : Fast f) (hg : Fast g) (hl : Fast l) (he : Fast e)
    (hb : ∀ q, 2≤l q) (fill : Bool) :
    BinaryPrinted (fun q => pvLetter (f q) (g q) (hb q) fill (e q)) := by
  have hm := pvSourceSpan_fast hf hg
  have hz := digit_function_fast.comp hf
  exact pvCut_print hf hl hm he (pvSuffix_fast fill hg he) hb
    (fun q => Nat.le_add_right _ _) (fun q => pvAddress_safe _ _ _ _ _)
    (pvAddress_fast (hm.comp TMPair.unpair.fst) (hz.comp TMPair.unpair.fst)
      ((index_fast.comp hg).comp TMPair.unpair.fst) (he.comp TMPair.unpair.fst))

theorem pvRewrite_print (hf : Fast f) (hg : Fast g) (hl : Fast l)
    (hn : ∀ q, 2≤f q) (hb : ∀ q, 2≤l q) (fill : Bool) :
    BinaryPrinted (fun q => pvRewrite (hn q) (g q) (hb q) fill) := by
  have hm := pvSourceSpan_fast hf hg
  have hz := digit_function_fast.comp hf
  have hq := BinaryPrinted.tab (D:=fun q => pvLetter (f q) (g q) (hb q) fill)
    hm (index_fast.comp hl) (pvCutFee_fast hf hl) hf (fun _ _ => le_rfl)
    (fun q => by have := hn q;omega)
    (pvLetter_print (hf.comp TMPair.unpair.fst) (hg.comp TMPair.unpair.fst)
      (hl.comp TMPair.unpair.fst) TMPair.unpair.snd (fun q => hb q.unpair.1) fill)
  exact (BinaryPrinted.fst (fun q => pvHead_pos (hn q))
    (fun q => digitLength (f q) (g q))).pair hq hm hz

theorem pvFits (hd : 2≤d) (n : ℕ) : 2≤d+n := hd.trans (Nat.le_add_right _ _)

def pvInsert (hn : 2≤n) (hd : 2≤d) := pvRewrite hn d (pvFits hd n) true
def pvErase (hn : 2≤n) (hd : 2≤d) := pvRewrite hn (d+n) hd false

def pvExtended (k : Fin (n+1)) (x : Word k.val d) : Bits (pvSourceSpan n (d+n)) :=
  join (code k) (code (Packed.mk (CosetPad.pad (Nat.le_of_lt_succ k.isLt) x)))

theorem pvInsert_run (hn : 2≤n) (hd : 2≤d) (k : Fin (n+1)) (x : Word k.val d) :
    ComputesBits (pvInsert hn hd) (pvWord hd k x) (pvExtended k x) :=
  pvRewrite_run hn _ true k _ _ (SchurFront.before_cut hd ⟨k,x⟩)
    (fun i hi => (CosetPad.pad_ge _ _ i hi).symm)

theorem pvErase_run (hn : 2≤n) (hd : 2≤d) (k : Fin (n+1)) (x : Word k.val d) :
    ComputesBits (pvErase hn hd) (pvExtended k x) (pvWord hd k x) := by
  refine pvRewrite_run hn hd false k _ _ (fun i hi => (SchurFront.before_cut hd ⟨k,x⟩ i hi).symm) ?_
  intro i hi
  rw [zeroWord,dif_neg (not_lt.mpr hi)]
  rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Frame
section

/-! # Retaining the length while changing the Fourier image frame -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control ShuffleLift
open GridFlagAux (turn pack_turn)
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
open SchurFront (FrameKey Series entries expanded addr)

def pvFrameStart (n d : ℕ) := bits (n+1)+digitLength n (d+n)
def pvFrameRead (n d j r : ℕ) :=
  if j=0 then r else pvAddress (pvSpan n d) (pvFrameStart n d) (bits (n+1)) j r

def pvFramePlace (n : ℕ) (fill : Bool) (j : ℕ) :=
  if j=0 then if fill then n else 0 else (j-1)/4

def pvFrameValue (n : ℕ) (fill : Bool) (j : ℕ) :=
  if fill then if j=0 then n else if (j-1)%4=0 then (j-1)/4 else 0 else 0

theorem pvFrameHead (n d : ℕ) : bits (n+1) ≤ pvSpan n d := Nat.le_add_right _ _

theorem pvFrameRead_safe (n d j : ℕ) :
    Accepts (pvSpan n d+2) (bits (n+1)) (pvFrameRead n d j) := by
  intro r hr
  rw [pvFrameRead]
  split
  · exact hr.trans_le ((pvFrameHead n d).trans (Nat.le_add_right _ _))
  exact pvAddress_safe _ _ _ _ _ r hr

def pvFrameField (hn : 2≤n) (d : ℕ) (fill : Bool) (j : ℕ) :=
  pvCut (Nat.le_succ_of_le hn) (pvFrameHead n d) (pvFramePlace n fill j)
    (pvFrameValue n fill j) (pvFrameRead_safe n d j)

def pvFrameSeries (w : FrameKey n d) (fill : Bool) : Series n :=
  entries (if fill then expanded w else SchurFront.reduced w)

def pvInputRecord (w : FrameKey n d) (fill : Bool) : Bits (pvSpan n d) :=
  join (code w.1) (join (code (Packed.mk w.2.1)) (code (Packed.mk (pvFrameSeries w fill))))

theorem pvInputRecord_full (k : Fin (n+1)) (μ : Sorted k d) (g : Perm k.val) :
    pvInputRecord (n:=n) (d:=d) ⟨k,padKey n d k μ,g⟩ true = pvFullFrame k μ g := by
  have h := SchurFront.packet_code (entries (expanded (n:=n) (d:=d) ⟨k,padKey n d k μ,g⟩))
  exact congrArg (fun x => join (code k) (join (code (Packed.mk (padKey n d k μ))) x)) h

theorem pvInputRecord_short (k : Fin (n+1)) (μ : Sorted k d) (g : Perm k.val) :
    pvInputRecord (n:=n) (d:=d) ⟨k,padKey n d k μ,g⟩ false = pvFrame k μ g := by
  have h := SchurFront.packet_code (entries (SchurFront.reduced (n:=n) (d:=d) ⟨k,padKey n d k μ,g⟩))
  exact congrArg (fun x => join (code k) (join (code (Packed.mk (padKey n d k μ))) x)) h

theorem pvAddr_eq (i : Fin n) (a : Fin 4) :
    (addr i a).val = (a.val+4*i.val)+1 := rfl

theorem pvPlace_addr (i : Fin n) (a : Fin 4) (fill : Bool) :
    pvFramePlace n fill (addr i a).val = i.val := by
  rw [pvFramePlace,pvAddr_eq,if_neg (by omega)]
  omega

theorem pvValue_addr (i : Fin n) (a : Fin 4) (fill : Bool) :
    pvFrameValue n fill (addr i a).val = if fill then
      (if a = 0 then i.castSucc else (0 : Fin (n+1))).val else 0 := by
  rw [pvFrameValue,pvAddr_eq,if_neg (by omega : a.val + 4*i.val + 1 ≠ 0),Nat.add_sub_cancel,
    show (a.val+4*i.val)%4 = a.val by omega,show (a.val+4*i.val)/4 = i.val by omega]
  split_ifs <;> first | rfl | omega

theorem pvAddr_read (w : FrameKey n d) (fill : Bool) (i : Fin n) (a : Fin 4)
    (hv : AtBits v 0 (pvInputRecord w fill)) (hz : FixedPair v (pvSpan n d)) :
    Encodes v (bits (n+1)) (pvFrameRead n d (addr i a).val)
      (pvFrameSeries w fill (addr i a)).val := by
  have h := (at_join.mp (at_join.mp hv).2).2
  rw [Nat.zero_add] at h
  have ha : pvFrameStart n d+(n*4+1)*bits (n+1) ≤ pvSpan n d := (Nat.add_assoc _ _ _).le
  have he : pvFrameRead n d (addr i a).val =
      pvAddress (pvSpan n d) (pvFrameStart n d) (bits (n+1)) (addr i a).val := by
    funext j
    rw [pvFrameRead,if_neg (by rw [pvAddr_eq];omega)]
  rw [he]
  exact pvAddress_run h _ ha hz _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Frame Run
section

/-! # Two-way computation of every Fourier record at coherent length -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control ShuffleLift
open GridFlagAux (turn pack_turn)
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
open SchurFront (FrameKey Series entries expanded addr)

theorem pvFrameField_run (hn : 2≤n) (w : FrameKey n d) (fill : Bool) (j : Fin (n*4+1)) :
    ComputesBits (pvFrameField hn d fill j.val) (pvInputRecord w (!fill))
      (code (pvFrameSeries w fill j)) := by
  have hi : pvFramePlace n fill j.val ≤ n := by
    unfold pvFramePlace
    split_ifs <;> omega
  refine pvCut_run _ _ hi _ _ _ w.1 (fun _ hv => reads_seq (at_join.mp hv).1) ?_ ?_
  · intro hj v hv hz
    cases j using Fin.cases with
    | zero =>
      cases fill
      · exact (reads_word (fin_numbered w.1)).mp (reads_seq (at_join.mp hv).1)
      · change n < w.1.val at hj
        omega
    | succ j =>
      obtain ⟨⟨i,a⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin 4 ≃ Fin (n*4)).surjective j
      change pvFramePlace n fill (addr i a).val < _ at hj
      rw [pvPlace_addr] at hj
      have ht : (pvFrameSeries w fill (addr i a)).val = (pvFrameSeries w (!fill) (addr i a)).val := by
        cases fill
        · exact (SchurFront.same_entry w i a hj).symm
        · exact SchurFront.same_entry w i a hj
      exact ht.symm ▸ pvAddr_read w (!fill) i a hv hz
  intro hj
  cases j using Fin.cases with
  | zero =>
    cases fill
    · change w.1.val ≤ 0 at hj
      exact Nat.eq_zero_of_le_zero hj |>.symm
    · rfl
  | succ j =>
    obtain ⟨⟨i,a⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin 4 ≃ Fin (n*4)).surjective j
    change w.1.val ≤ pvFramePlace n fill (addr i a).val at hj
    rw [pvPlace_addr] at hj
    change pvFrameValue n fill (addr i a).val = _
    rw [pvValue_addr]
    cases fill
    · exact (SchurFront.zero_entry w i a hj).symm
    · exact (SchurFront.fixed_entry w i a hj).symm

theorem pvSpectator_pos (hn : 2≤n) (d : ℕ) : 0<digitLength n (d+n) :=
  Nat.mul_pos (by omega) (Nat.clog_pos (by decide) (by omega))

def pvFrameMap (hn : 2≤n) (d : ℕ) (fill : Bool) : BinaryMap (pvSpan n d) (pvSpan n d) :=
  (BinaryMap.fst (pvHead_pos hn) (decodeSrcSpan n (d+n))).pair
    ((BinaryMap.slice (pvSpectator_pos hn d) (bits (n+1))
      (Nat.add_le_add_left (Nat.le_add_right _ _) _)).pair
      (BinaryMap.tab (pvFrameField hn d fill) (pvCutFee n (n+1)) (fun _ => le_rfl)
        (Nat.succ_pos (n*4))))

theorem pvFrameMap_run (hn : 2≤n) (w : FrameKey n d) (fill : Bool) :
    ComputesBits (pvFrameMap hn d fill) (pvInputRecord w (!fill)) (pvInputRecord w fill) := by
  apply (ComputesBits.fst (pvHead_pos hn) _ _).pair
  apply ComputesBits.pair
  · intro v hv _
    have hh := (at_join.mp (at_join.mp hv).2).1
    rw [zero_add] at hh
    exact hh
  exact ComputesBits.tab (D:=pvFrameField hn d fill) (k:=pvCutFee n (n+1)) (Z:=fun j => code (pvFrameSeries w fill j))
    (fun _ => le_rfl) (Nat.succ_pos _) (pvFrameField_run hn w fill)

theorem pvFrameMap_count (hn : 2≤n) (d : ℕ) (fill : Bool) :
    (pvFrameMap hn d fill).count = pvCutFee n (n+1)*(n*4+1) := by
  change 0+(0+pvCutFee n (n+1)*(n*4+1)) = _
  rw [zero_add,zero_add]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Frame TM
section

/-! # Definition 2.1 generation of the reduction and expansion of the Fourier frame -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control ShuffleLift
open GridFlagAux (turn pack_turn)
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
open SchurFront (FrameKey Series entries expanded addr)

theorem pvFrameSpan_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => pvSpan (f q) (g q)) :=
  nplus (digit_function_fast.comp hf) (decodeSrcSpan_fast hf (nplus hg hf))

theorem pvFrameRead_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    TableBits (fun q => pvFrameRead (f q) (g q) (e q)) := by
  intro j hj
  exact fast_if_eq (z:=0) he hj (pvAddress_fast (pvFrameSpan_fast hf hg)
    (pvSourceSpan_fast hf (nplus hg hf)) (digit_function_fast.comp hf) he hj)

theorem pvFramePlace_fast (hf : Fast f) (he : Fast e) (fill : Bool) :
    Fast (fun q => pvFramePlace (f q) fill (e q)) := by
  have hl := TMDiv.nat_div.comp ((nat_sub.comp (he.pair (fast_const 1))).pair (fast_const 4))
  cases fill
  · exact fast_if_eq (z:=0) he (fast_const 0) hl
  · exact fast_if_eq (z:=0) he hf hl

theorem pvFrameValue_fast (hf : Fast f) (he : Fast e) (fill : Bool) :
    Fast (fun q => pvFrameValue (f q) fill (e q)) := by
  have ht := (nat_sub.comp (he.pair (fast_const 1))).pair (fast_const 4)
  cases fill
  · exact fast_const 0
  · exact fast_if_eq (z:=0) he hf
      (fast_if_eq (z:=0) (TMDiv.nat_mod.comp ht) (TMDiv.nat_div.comp ht) (fast_const 0))

theorem pvFrameField_print (hf : Fast f) (hg : Fast g) (he : Fast e)
    (hn : ∀ q, 2≤f q) (fill : Bool) :
    BinaryPrinted (fun q => pvFrameField (hn q) (g q) fill (e q)) :=
  pvCut_print hf (nplus hf (fast_const 1)) (pvFrameSpan_fast hf hg)
    (pvFramePlace_fast hf he fill) (pvFrameValue_fast hf he fill)
    (fun q => Nat.le_succ_of_le (hn q)) (fun q => pvFrameHead (f q) (g q))
    (fun q => pvFrameRead_safe (f q) (g q) (e q))
    (pvFrameRead_fast (hf.comp TMPair.unpair.fst) (hg.comp TMPair.unpair.fst) (he.comp TMPair.unpair.fst))

theorem pvFrameMap_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (fill : Bool) :
    BinaryPrinted (fun q => pvFrameMap (hn q) (g q) fill) := by
  have hm := pvFrameSpan_fast hf hg
  have hw := digit_function_fast.comp hf
  have hl := digitLength_fast hf (nplus hg hf)
  have hs := BinaryPrinted.slice (f:=fun q => pvSpan (f q) (g q))
    (fun q => pvSpectator_pos (hn q) (g q))
    (fun q => Nat.add_le_add_left (Nat.le_add_right _ _) _) hw
  have ht := BinaryPrinted.tab (D:=fun q => pvFrameField (hn q) (g q) fill)
    hm hw (pvCutFee_fast hf (nplus hf (fast_const 1)))
    (nplus (nprod hf (fast_const 4)) (fast_const 1))
    (fun _ _ => le_rfl) (fun _ => Nat.succ_pos _)
    (pvFrameField_print (hf.comp TMPair.unpair.fst) (hg.comp TMPair.unpair.fst)
      TMPair.unpair.snd (fun q => hn q.unpair.1) fill)
  exact (BinaryPrinted.fst (fun q => pvHead_pos (hn q))
    (fun q => decodeSrcSpan (f q) (g q+f q))).pair (hs.pair ht hm hl) hm hw

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Setup
section

/-! # Uniform reversible setup of the capacity word and its coherent length -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control ShuffleLift
open GridFlagAux (turn pack_turn)
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
open SchurFront (FrameKey Series entries expanded addr)

def pvSetupWidth (n d : ℕ) :=
  pvSourceSpan n d+pvSourceSpan n (d+n)+(0+pvCutFee n (d+n)*n)+(0+pvCutFee n d*n)+3

def pvSetup (hn : 2≤n) (hd : 2≤d) : Circuit (pvSetupWidth n d) :=
  codec (pvInsert hn hd) (pvErase hn hd)

theorem pvSetupIn (n d : ℕ) : pvSourceSpan n d ≤ pvSetupWidth n d := by
  unfold pvSetupWidth
  omega

theorem pvSetupOut (n d : ℕ) : pvSourceSpan n (d+n) ≤ pvSetupWidth n d := by
  unfold pvSetupWidth
  omega

theorem pvSetup_run (hn : 2≤n) (hd : 2≤d) (k : Fin (n+1)) (x : Word k.val d) :
    run (pvSetup hn hd) (basisPad (pvSetupWidth n d) (pvWord hd k x)) =
      basisPad (pvSetupWidth n d) (pvExtended k x) := by
  rw [basisPad_eq (pvSetupIn n d),basisPad_eq (pvSetupOut n d)]
  exact codec_run (pvInsert_run hn hd k x) (pvErase_run hn hd k x)

theorem pvLeading (x : Bits n) (y : Bits m) (h : m≤b) (hb : n+b≤N) :
    basisPad N (join x (Reach.leading b y)) = basisPad N (join x y) := by
  rw [basisPad_eq hb,basisPad_eq ((Nat.add_le_add_left h n).trans hb),
    ← ReachPad_comp (Nat.add_le_add_left h n) hb]
  have he := Reach.pad_front h x (ket y)
  rw [slot_ket,pack_turn,ReachPad_ket h,slot_ket,pack_turn] at he
  exact congrArg (ReachPad hb) he.symm

theorem pvExtended_eq (k : Fin (n+1)) (x : Word k.val d) (h : pvInputSpan n d≤N) :
    basisPad N (pvPadded k x) = basisPad N (pvExtended k x) := by
  unfold pvPadded pvExtended
  rw [SchurFront.packed_input]
  exact pvLeading _ _ (SchurCode.word_fits n (d+n)) h

theorem pvSetup_widen (hn : 2≤n) (hd : 2≤d) (h : pvSetupWidth n d≤N)
    (ho : pvInputSpan n d≤N) (a : VariableInput n d) :
    run (widen h (pvSetup hn hd)) (ReachPad ((pvSetupIn n d).trans h) (pvSource hd a)) =
      ReachPad ho (pvPaddedInput a) := by
  have he (k : Fin (n+1)) (x : Word k.val d) :
      run (widen h (pvSetup hn hd)) (ReachPad ((pvSetupIn n d).trans h) (ket (pvWord hd k x))) =
        ReachPad ho (ket (pvPadded k x)) := by
    rw [← basisPad_eq,← basisPad_eq,pvExtended_eq k x ho]
    exact widen_padded h (pvSetupIn n d) (pvSetupOut n d) (pvSetup_run hn hd k x)
  simp only [pvSource,pvPaddedInput,map_sum,map_smul,he]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Trim
section

/-! # Cleaning the padded permutation while retaining the packed spectator -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control ShuffleLift
open GridFlagAux (turn pack_turn)
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
open SchurFront (FrameKey Series entries expanded addr)

def pvTrimCount (n : ℕ) := 0+(0+pvCutFee n (n+1)*(n*4+1))
def pvTrimWidth (n d : ℕ) := pvSpan n d+pvSpan n d+pvTrimCount n+pvTrimCount n+3

def pvTrim (hn : 2≤n) (d : ℕ) : Circuit (pvTrimWidth n d) :=
  codec (pvFrameMap hn d false) (pvFrameMap hn d true)

theorem pvTrimFit (n d : ℕ) : pvSpan n d ≤ pvTrimWidth n d := by
  unfold pvTrimWidth
  omega

theorem pvTrim_run (hn : 2≤n) (k : Fin (n+1)) (μ : Sorted k d) (g : Perm k.val) :
    run (pvTrim hn d) (basisPad (pvTrimWidth n d) (pvFullFrame k μ g)) =
      basisPad (pvTrimWidth n d) (pvFrame k μ g) := by
  rw [← pvInputRecord_full,← pvInputRecord_short,basisPad_eq (pvTrimFit n d),basisPad_eq (pvTrimFit n d)]
  let w : FrameKey n d := ⟨k,padKey n d k μ,g⟩
  exact codec_run (pvFrameMap_run hn w false) (pvFrameMap_run hn w true)

theorem pvTrim_widen (hn : 2≤n) (h : pvTrimWidth n d≤N)
    (ho : pvSpan n d≤N) (a : VariableInput n d) :
    run (widen h (pvTrim hn d)) (ReachPad ho (pvFullImages a)) =
      ReachPad ho (pvImages a) := by
  have he (k : Fin (n+1)) (μ : Sorted k d) (g : Perm k.val) :
      run (widen h (pvTrim hn d)) (ReachPad ho (ket (pvFullFrame k μ g))) =
        ReachPad ho (ket (pvFrame k μ g)) := by
    rw [← basisPad_eq,← basisPad_eq]
    exact widen_padded h (pvTrimFit n d) (pvTrimFit n d) (pvTrim_run hn k μ g)
  simp only [pvFullImages,pvImages,map_sum,map_smul,he]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Relative
section

/-! # Relative error and orthogonal decomposition by retained word length -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control ShuffleLift
open GridFlagAux (turn pack_turn)
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
open SchurFront (FrameKey Series entries expanded addr)

open SchurFront (state state_smul UnitInput keep series_norm extendInput extent_norm wireStart)
open Coset (fullJ)
open CosetPad (pad sorted perm)
def pvLifted (x : Word n d → ℂ) :=
  ∑ μ : Coset.Sorted n (Fin d), ∑ g : Perm n, fullJ x μ g •
    ket (join (code (Packed.mk μ.val)) ((FourierCode.code n).input ⟨Fin.last n,g⟩))

theorem pvLifted_smul (z : ℂ) (x : Word n d → ℂ) : pvLifted (z • x) = z • pvLifted x := by
  simp only [pvLifted,Finset.smul_sum,fullJ,Coset.J,Pi.smul_apply,smul_eq_mul,smul_smul,
    mul_left_comm]

theorem pvRelative {δ : ℝ} (c : Circuit N) (hx : (SchurCode.code n d).wires ≤ N)
    (hy : packedMiddleWidth n d ≤ N)
    (h : ∀ x : UnitInput n d, ‖run c (ReachPad hx (state x.val)) -
      ReachPad hy (pvLifted x.val)‖ ≤ δ) (x : Word n d → ℂ) :
    ‖run c (ReachPad hx (state x)) - ReachPad hy (pvLifted x)‖ ≤ δ*‖state x‖ := by
  by_cases hz : ‖state x‖ = 0
  · have he : x = 0 := by
      funext j
      have hj := SchurCode.load_on_code (SchurCode.code n d).input x j
      rw [← hj]
      change state x _ = _
      rw [norm_eq_zero.mp hz]
      rfl
    rw [hz,mul_zero,norm_eq_zero.mp hz,he]
    simp [pvLifted,fullJ,Coset.J]
  let z : ℂ := (‖state x‖ : ℂ)⁻¹
  have hn : ‖z‖ = ‖state x‖⁻¹ := by simp [z]
  have hu : ‖state (z • x)‖ = 1 := by
    rw [state_smul,norm_smul,hn,inv_mul_cancel₀ hz]
  have he := h ⟨z • x,hu⟩
  simp only [state_smul,pvLifted_smul,map_smul,← smul_sub,norm_smul,hn] at he
  rw [mul_comm]
  exact (inv_mul_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp he

theorem pvWireStart_eq (a : VariableInput n d) : wireStart a = pvPaddedInput a :=
  SchurFront.start_eq a

theorem pvFullImages_eq (a : VariableInput n d) :
    (∑ k, keep k (pvLifted (extendInput a k))) = pvFullImages a := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have he := CosetPad.sum_output (Nat.le_of_lt_succ k.isLt) (a.val k)
    (fun μ g => ket (join (code (Packed.mk μ.val)) ((FourierCode.code n).input ⟨Fin.last n,g⟩)))
  refine (congrArg (keep k) he).trans ?_
  simp only [SchurFront.keep,map_sum,map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn]
  rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Series
section

/-! # A single uniformly generated coset circuit controls all active lengths -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control ShuffleLift
open GridFlagAux (turn pack_turn)
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
open SchurFront (FrameKey Series entries expanded addr)

open SchurFront (state keep wireStart extendInput extent_norm series_norm UnitInput)

def pvSeriesWidth (n d q : ℕ) := bits (n+1)+cosetFrontWidth n (d+n) q

def pvSeries (n d q : ℕ) : Circuit (pvSeriesWidth n d q) := carry (bits (n+1)) (cosetFront n (d+n) q)

theorem pvSeriesIn (n d q : ℕ) : pvInputSpan n d ≤ pvSeriesWidth n d q :=
  Nat.add_le_add_left (cosetFrontIn n (d+n) q) _

theorem pvSeriesOut (n d q : ℕ) : pvSpan n d ≤ pvSeriesWidth n d q :=
  Nat.add_le_add_left (cosetFrontOut n (d+n) q) _

theorem pvSeries_run (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (x : VariableInput n d) :
    ‖run (pvSeries n d q) (ReachPad (pvSeriesIn n d q) (pvPaddedInput x)) -
      ReachPad (pvSeriesOut n d q) (pvFullImages x)‖ ≤ 1/(q:ℝ) := by
  rw [← pvWireStart_eq,← pvFullImages_eq]
  let δ : ℝ := 1/(q:ℝ)
  have hδ : 0≤δ := by unfold δ; positivity
  let N := cosetFrontWidth n (d+n) q
  let c := cosetFront n (d+n) q
  have hx : (SchurCode.code n (d+n)).wires ≤ N := cosetFrontIn n (d+n) q
  have hy : width (Packed n (Fin (d+n))) + (FourierCode.code n).wires ≤ N := cosetFrontOut n (d+n) q
  let t := width (Fin (n+1))
  let e := turn (flat t N)
  have he : ∀ y : UnitInput n (d+n), ‖run c (ReachPad hx (state y.val)) -
      ReachPad hy (pvLifted y.val)‖ ≤ δ := cosetFront_run hn (pvFits hd n) hq
  change ‖run (place e c) (ReachPad (Nat.add_le_add_left hx t) (wireStart x)) -
    ReachPad (Nat.add_le_add_left hy t) (∑ k, keep k (pvLifted (extendInput x k)))‖ ≤ δ
  let r (k : Fin (n+1)) :=
    run c (ReachPad hx (state (extendInput x k))) - ReachPad hy (pvLifted (extendInput x k))
  have hp (k : Fin (n+1)) :
      run (place e c) (ReachPad (Nat.add_le_add_left hx t) (keep k (state (extendInput x k)))) -
      ReachPad (Nat.add_le_add_left hy t) (keep k (pvLifted (extendInput x k))) =
        keep k (r k) := by
    unfold SchurFront.keep r
    rw [Reach.pad_front hx,Reach.pad_front hy,slot_run,map_sub]
  apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
  simp only [wireStart,map_sum,← Finset.sum_sub_distrib,hp]
  rw [series_norm]
  calc
    _ ≤ ∑ k, δ^2 * ‖state (extendInput x k)‖^2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (pvRelative c hx hy he (extendInput x k)) 2
    _ = δ^2 := by rw [← Finset.mul_sum,extent_norm,mul_one]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Circuit
section

/-! # Complete coherent front end including exact insertion, one full transform and exact trimming -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control ShuffleLift
open GridFlagAux (turn pack_turn)
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
open SchurFront (FrameKey Series entries expanded addr)

def pvFrontWidth (n d q : ℕ) := pvSetupWidth n d+pvSeriesWidth n d q+pvTrimWidth n d

theorem pvSetupFit (n d q : ℕ) : pvSetupWidth n d ≤ pvFrontWidth n d q := by
  unfold pvFrontWidth;omega

theorem pvSeriesFit (n d q : ℕ) : pvSeriesWidth n d q ≤ pvFrontWidth n d q := by
  unfold pvFrontWidth;omega

theorem pvTrimRoom (n d q : ℕ) : pvTrimWidth n d ≤ pvFrontWidth n d q := by
  unfold pvFrontWidth;omega

theorem pvFrontIn (n d q : ℕ) : pvSourceSpan n d ≤ pvFrontWidth n d q :=
  (pvSetupIn n d).trans (pvSetupFit n d q)

theorem pvFrontOut (n d q : ℕ) : pvSpan n d ≤ pvFrontWidth n d q :=
  (pvSeriesOut n d q).trans (pvSeriesFit n d q)

def pvFront (hn : 2≤n) (hd : 2≤d) (q : ℕ) : Circuit (pvFrontWidth n d q) :=
  widen (pvSetupFit n d q) (pvSetup hn hd) ++
  widen (pvSeriesFit n d q) (pvSeries n d q) ++
  widen (pvTrimRoom n d q) (pvTrim hn d)

theorem pvFront_run (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (x : VariableInput n d) :
    ‖run (pvFront hn hd q) (ReachPad (pvFrontIn n d q) (pvSource hd x)) -
      ReachPad (pvFrontOut n d q) (pvImages x)‖ ≤ 1/(q:ℝ) := by
  have hm := pvSeriesFit n d q
  have hi := (pvSeriesIn n d q).trans hm
  rw [pvFront,run_append,run_append,pvSetup_widen hn hd _ hi x,
    ← pvTrim_widen hn (pvTrimRoom n d q) _ x,← map_sub,LinearIsometryEquiv.norm_map,
    ← ReachPad_comp (pvSeriesIn n d q) hm,widen_run,← ReachPad_comp (pvSeriesOut n d q) hm,
    ← map_sub,LinearIsometry.norm_map]
  exact pvSeries_run hn hd hq x

theorem pvFront_reverse (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (x : VariableInput n d) :
    ‖run (dagger (pvFront hn hd q)) (ReachPad (pvFrontOut n d q) (pvImages x)) -
      ReachPad (pvFrontIn n d q) (pvSource hd x)‖ ≤ 1/(q:ℝ) := by
  rw [run_dagger,← (run (pvFront hn hd q)).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact pvFront_run hn hd hq x

theorem pvSource_norm (hn : 2≤n) (hd : 2≤d) (x : VariableInput n d) :
    ‖pvSource hd x‖ = 1 := by
  have h := congrArg norm (pvSetup_widen hn hd (pvSetupFit n d 0)
    ((pvSeriesIn n d 0).trans (pvSeriesFit n d 0)) x)
  rw [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,LinearIsometry.norm_map,
    ← pvWireStart_eq,SchurFront.wireStart] at h
  refine h.trans ?_
  have he := SchurFront.series_norm (fun k => SchurFront.state (SchurFront.extendInput x k))
  rw [SchurFront.extent_norm x] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mp
    (he.trans (one_pow 2).symm)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Print
section

/-! # Binary gate generation for arbitrary fast capacity, alphabet and precision parameters -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control ShuffleLift
open GridFlagAux (turn pack_turn)
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
open SchurFront (FrameKey Series entries expanded addr)

theorem pvSetup_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => pvSetupWidth (f q) (g q))
      (fun q => pvSetup (hn q) (hd q)) :=
  codec_print (pvSourceSpan_fast hf hg) (pvSourceSpan_fast hf (nplus hg hf))
    (pvRewrite_print hf hg (nplus hg hf) hn (fun q => pvFits (hd q) (f q)) true)
    (pvRewrite_print hf (nplus hg hf) hg hn hd false)

theorem pvTrim_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) :
    Uniform parameters (fun q => pvTrimWidth (f q) (g q))
      (fun q => pvTrim (hn q) (g q)) :=
  codec_print (pvFrameSpan_fast hf hg) (pvFrameSpan_fast hf hg)
    (pvFrameMap_print hf hg hn false) (pvFrameMap_print hf hg hn true)

theorem pvSeries_print (hf : Fast f) (hg : Fast g) (hl : Fast l)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => pvSeriesWidth (f q) (g q) (l q))
      (fun q => pvSeries (f q) (g q) (l q)) :=
  carry_uniform (cosetFront_print hf (nplus hg hf) hl hn (fun q => pvFits (hd q) (f q)))
    (digit_function_fast.comp hf)

theorem pvSetupWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => pvSetupWidth (f q) (g q)) :=
  nplus (nplus (nplus (nplus (pvSourceSpan_fast hf hg) (pvSourceSpan_fast hf (nplus hg hf)))
    (nplus (fast_const 0) (nprod (pvCutFee_fast hf (nplus hg hf)) hf)))
    (nplus (fast_const 0) (nprod (pvCutFee_fast hf hg) hf))) (fast_const 3)

theorem pvTrimWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => pvTrimWidth (f q) (g q)) := by
  have hs := pvFrameSpan_fast hf hg
  have ht := nplus (fast_const 0) (nplus (fast_const 0)
    (nprod (pvCutFee_fast hf (nplus hf (fast_const 1))) (nplus (nprod hf (fast_const 4)) (fast_const 1))))
  exact nplus (nplus (nplus (nplus hs hs) ht) ht) (fast_const 3)

theorem pvSeriesWidth_fast (hf : Fast f) (hg : Fast g) (hl : Fast l) :
    Fast (fun q => pvSeriesWidth (f q) (g q) (l q)) :=
  nplus (digit_function_fast.comp hf) (cosetFrontWidth_fast hf (nplus hg hf) hl)

theorem pvFrontWidth_fast (hf : Fast f) (hg : Fast g) (hl : Fast l) :
    Fast (fun q => pvFrontWidth (f q) (g q) (l q)) :=
  nplus (nplus (pvSetupWidth_fast hf hg) (pvSeriesWidth_fast hf hg hl)) (pvTrimWidth_fast hf hg)

theorem pvFront_print (hf : Fast f) (hg : Fast g) (hl : Fast l)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => pvFrontWidth (f q) (g q) (l q))
      (fun q => pvFront (hn q) (hd q) (l q)) := by
  have hw := pvFrontWidth_fast hf hg hl
  exact TMAdjoint.uniform_append
    (TMAdjoint.uniform_append
      (widen_uniform (pvSetup_print hf hg hn hd) hw (fun _ => pvSetupFit _ _ _))
      (widen_uniform (pvSeries_print hf hg hl hn hd) hw (fun _ => pvSeriesFit _ _ _)))
    (widen_uniform (pvTrim_print hf hg hn) hw (fun _ => pvTrimRoom _ _ _))

theorem pvFront_reverse_print (hf : Fast f) (hg : Fast g) (hl : Fast l)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => pvFrontWidth (f q) (g q) (l q))
      (fun q => dagger (pvFront (hn q) (hd q) (l q))) :=
  TMAdjoint.uniform_dagger (pvFront_print hf hg hl hn hd)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Budget
section

/-! # Linear gate count up to logarithmic factors for both changes of frame -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control ShuffleLift
open GridFlagAux (turn pack_turn)
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
open SchurFront (FrameKey Series entries expanded addr)

local notation "B" => SmallCycleControl.bits

theorem pvHeader_bound (hn : 2≤n) (d : ℕ) :
    bits (n+1) ≤ packetInScale n d := by
  have ha : bits (n+1) ≤ B d+B n+1 := (Nat.le_add_left (B n) (B d)).trans (Nat.le_succ _)
  exact ha.trans ((Nat.le_mul_of_pos_left _ (by omega : 0<n)).trans (packetInScale_base n d))

theorem pvSource_bound (hn : 2≤n) (ha : a≤d) :
    pvSourceSpan n a ≤ 2*packetInScale n d := by
  have ht : digitLength n a ≤ digitLength n d :=
    Nat.mul_le_mul_left n (Nat.clog_mono_right 2 ha)
  have h₁ := pvHeader_bound hn d
  have h₂ := ht.trans (packetInHardware n d).2.1
  unfold pvSourceSpan
  omega

theorem pvCut_bound (n : ℕ) (ha : a≤d+1) :
    n*pvCutFee n a ≤ 11*packetInScale n d := by
  have hu : bits a ≤ B d := Nat.clog_mono_right 2 ha
  have ht : pvCutFee n a ≤ 11*(B d+B n+1) := by
    change 2+(1+7*B n+4*bits a) ≤ _
    omega
  exact ((Nat.mul_le_mul_left n ht).trans_eq (Nat.mul_left_comm n 11 _)).trans
    (Nat.mul_le_mul_left _ (packetInScale_base n d))

theorem pvSetup_bound (hn : 2≤n) (hd : 2≤d) :
    pvSetupWidth n d + (pvSetup hn hd).length ≤ 300*packetInScale n (d+n) := by
  have hs := pvSource_bound hn (Nat.le_add_right d n)
  have ht := pvSource_bound hn (le_refl (d+n))
  have hu := pvCut_bound (d:=d+n) n (Nat.le_succ _)
  have hv := pvCut_bound (d:=d+n) n ((Nat.le_add_right d n).trans (Nat.le_succ _))
  have hp := (packetInHardware n (d+n)).1
  rw [Nat.mul_comm n] at hu hv
  have he := codec_fee (pvInsert hn hd) (pvErase hn hd)
  rw [pvInsert,pvErase,pvRewrite_count,pvRewrite_count] at he
  refine (Nat.add_le_add_left he (pvSetupWidth n d)).trans ?_
  unfold pvSetupWidth
  omega

theorem pvTrimCount_bound (hn : 2≤n) (d : ℕ) :
    pvTrimCount n ≤ 55*packetInScale n (d+n) := by
  have hu := pvCut_bound (d:=d+n) (a:=n+1) n (by omega)
  have hv := Nat.mul_le_mul_left (pvCutFee n (n+1)) (show n*4+1 ≤ 5*n by omega)
  rw [Nat.mul_left_comm,Nat.mul_comm _ n] at hv
  unfold pvTrimCount
  omega

theorem pvTrim_bound (hn : 2≤n) (d : ℕ) :
    pvTrimWidth n d + (pvTrim hn d).length ≤ 1500*packetInScale n (d+n) := by
  have hp := (packetInHardware n (d+n)).1
  have hw := (cosetCoreHardware hn (d+n)).2.2
  have hh := pvHeader_bound hn (d+n)
  have hs : pvSpan n d ≤ 7*packetInScale n (d+n) := by
    change bits (n+1)+packedMiddleWidth n (d+n) ≤ _
    omega
  have ht := pvTrimCount_bound hn d
  have he := codec_fee (pvFrameMap hn d false) (pvFrameMap hn d true)
  change (pvTrim hn d).length ≤ 12*(pvTrimCount n+pvTrimCount n)+pvSpan n d+2*pvSpan n d at he
  refine (Nat.add_le_add_left he (pvTrimWidth n d)).trans ?_
  unfold pvTrimWidth
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front
section

/-! # Lemma 3.1 coherent front end with one circuit and one uniform generator -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control ShuffleLift
open GridFlagAux (turn pack_turn)
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
open SchurFront (FrameKey Series entries expanded addr)

theorem pvFront_additive (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    pvFrontWidth n d q + (pvFront hn hd q).length ≤
      10000*packetInScale n (d+n) + 81000000*cosetOrderScale n q := by
  have hs := pvSetup_bound hn hd
  have ht := pvTrim_bound hn d
  have hw := cosetFront_additive hn (pvFits hd n) q
  have hb := pvHeader_bound hn (d+n)
  have he : (pvSeries n d q).length = (cosetFront n (d+n) q).length :=
    SchurControl.length _ _
  rw [pvFront,List.length_append,List.length_append,widen_length,widen_length,
    widen_length,he]
  rw [pvFrontWidth,pvSeriesWidth]
  omega

theorem pvFront_bound (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    pvFrontWidth n d q + (pvFront hn hd q).length ≤
      163000000*cosetFrontScale n (d+n) q := by
  have hc := pvFront_additive hn hd q
  obtain ⟨hs,ht⟩ := cosetFront_scales n (d+n) q
  omega

end FourierSchur.SmallUniform

end
end

-- Recursive Transform Front Published
section

/-! A concrete coherent coset preparation for all retained lengths.
The circuit and its inverse use the same packed interface, and the
precision register is a binary natural number. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform.Front
open Model SmallUniform
open RecursiveCompiler.Direct.Explicit (Box Wiring)
open InteractionLayerNext (Printed)
open EffectiveLibraryBits
variable {n d q v : ℕ} {f g p : ℕ → ℕ}

def ordinary (hn : 2 ≤ n) (hd : 2 ≤ d) (q : ℕ) : Box :=
  ⟨pvFrontWidth n d q,pvFront hn hd q⟩

theorem ordinary_print (hf : Fast f) (hg : Fast g) (hp : Fast p)
    (hn : ∀ i, 2 ≤ f i) (hd : ∀ i, 2 ≤ g i) :
    Printed (fun i => ordinary (hn i) (hd i) (p i)) :=
  ⟨pvFrontWidth_fast hf hg hp,pvFront_print hf hg hp hn hd,pvFront_reverse_print hf hg hp hn hd⟩

theorem ordinary_fee (hn : 2 ≤ n) (hd : 2 ≤ d) (q : ℕ) :
    (ordinary hn hd q).1 + (ordinary hn hd q).2.length ≤
      163000000*cosetFrontScale n (d+n) q :=
  pvFront_bound hn hd q

theorem ordinary_ports {c : Box} {δ : ℝ} (hd : 2≤d)
    (h : RecursiveCompiler.Direct.Explicit.Link c (pvSource (n:=n) hd) pvImages δ) :
    Physical c n d hd δ := by
  have a : source (n:=n) hd = pvSource hd := rfl
  have b : framed (n:=n) (d:=d) = pvImages := rfl
  unfold Physical
  rw [a,b]
  exact h

theorem ordinary_actual (hn : 2 ≤ n) (hd : 2 ≤ d) (hq : 0 < q) :
    Physical (ordinary hn hd q) n d hd (1/(q:ℝ)) :=
  ordinary_ports hd ⟨pvFrontIn n d q,pvFrontOut n d q,pvFront_run hn hd hq⟩

theorem ordinary_wiring (hn : 2 ≤ n) (hd : 2 ≤ d) (hq : 0 < q) (v : ℕ) :
    Wiring (wrapped hn d (ordinary hn hd q)) n d v hd (1/(q:ℝ)) :=
  logical hn v (ordinary_actual hn hd hq)

end FourierSchur.RecursiveTransform.Front

end
end
