import FourierSchur.CircuitAssembly.StablePrint
import FourierSchur.Discretization.GridCutoffKernel
import FourierSchur.CircuitPrimitives.ShearGatesDigits
import FourierSchur.CircuitPrimitives.CountPhase

-- Main Shear Restore
section

/-! # Uniform exact division by the fixed denominator raised to the recursion depth -/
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

def unit (m w : ℕ) := (1 + (m-1)*2^(Nat.totient m*w))/m

theorem odd_positive (hm : Odd m) : 0<m := by
  obtain ⟨j,hj⟩ := hm
  omega

theorem unit_property (hm : Odd m) (w : ℕ) :
    unit m w * m ≡ 1 [MOD 2^w] := by
  have h := odd_positive hm
  have hp : 2^(Nat.totient m*w) ≡ 1 [MOD m] := by
    rw [pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient hm.coprime_two_right.symm).pow w
  have ht : m ∣ 1 + (m-1)*2^(Nat.totient m*w) := by
    have hb := (hp.mul_left (m-1)).add_left 1
    rw [Nat.mul_one,show 1+(m-1)=m by omega] at hb
    exact (hb.dvd_iff (dvd_refl m)).mpr (dvd_refl m)
  have hh : 2^w ∣ 2^(Nat.totient m*w) :=
    pow_dvd_pow _ (by simpa only [one_mul] using Nat.mul_le_mul_right w (show 1≤m.totient from Nat.totient_pos.mpr h))
  rw [unit,Nat.div_mul_cancel ht]
  simpa only [Nat.mul_zero,Nat.add_zero] using
    (hh.modEq_zero_nat.mul_left (m-1)).add_left 1

theorem unit_power (hm : Odd m) (w k : ℕ) :
    BitVec.ofNat w (unit m w ^ k) * BitVec.ofInt w ((m:ℤ)^k) = BitVec.ofNat w 1 := by
  have h := (unit_property hm w).pow k
  rw [mul_pow,one_pow] at h
  rw [show (m:ℤ)^k = ((m^k : ℕ) : ℤ) by simp,BitVec.ofInt_natCast,
    ← BitVec.ofNat_mul]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  exact h

theorem unit_fast (m : ℕ) (hg : Small g) :
    Fast (fun q => unit m (g q)) :=
  TMDiv.nat_div.comp ((nplus (fast_const 1) (nprod (fast_const (m-1))
    (A2TMSqrt.power ((Small.const (Nat.totient m)).mul hg)))).pair (fast_const m))

structure Divisor (d : ℕ) where
  s : ℕ
  base : ℕ
  odd : Odd base
  eqn : d = 2^s*base
  bound : s≤d

theorem divisor_exists (hd : 0<d) : Nonempty (Divisor d) := by
  obtain ⟨s,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  have ht : 2^s∣d := ⟨m,he⟩
  exact ⟨s,m,hm,he,(Nat.lt_two_pow_self (n:=s)).le.trans (Nat.le_of_dvd hd ht)⟩

def work (d k p : ℕ) := p+d*k

theorem room (D : Divisor d) (k p : ℕ) : D.s*k+p ≤ work d k p := by
  rw [Nat.add_comm]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right k D.bound) p

theorem recover (D : Divisor d) (k p : ℕ) (z : ℤ) :
    BitVec.extractLsb' (D.s*k) p
      (BitVec.ofNat (work d k p) (unit D.base (work d k p)^k) *
       BitVec.ofInt (work d k p) ((d:ℤ)^k * z)) = BitVec.ofInt p z := by
  have h : (d:ℤ) = 2^D.s * (D.base:ℤ) := by exact_mod_cast D.eqn
  have hz : (d:ℤ)^k * z = (D.base:ℤ)^k * ((2:ℤ)^(D.s*k) * z) := by
    rw [h,mul_pow,pow_mul]
    ring
  rw [hz,BitVec.ofInt_mul ((D.base:ℤ)^k),← BitVec.mul_assoc,unit_power D.odd,
    BitVec.one_mul,OddDivision.extract_pow_two (room D k p)]

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Scan Update TM
section

/-! # Printing all slot transitions in the same physical register order -/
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

theorem own_print (hf : Fast f) : BinaryPrinted (fun q => own (f q)) :=
  (positiveFlag_print (frame_fast hf) true).pair (current_print f) (frame_fast hf) (fast_const 1)

theorem lastSlot_print (hf : Fast f) (hg : Fast g) :
    BinaryPrinted (fun q => lastSlot (f q) (g q)) := by
  have he : Fast (fun q => (decide (g q=(f q+1)*3)).toNat) := by
    have ht := A2TM.choose (p:=fun q => g q=(f q+1)*3)
      (nat_eq.comp (hg.pair (nprod (nplus hf (fast_const 1)) (fast_const 3))))
      (fast_const 1) (fast_const 0)
    convert ht using 1
    funext q
    split <;> simp_all
  exact positiveConst_print (frame_fast hf) (fun _ => Nat.succ_pos 0) he

theorem nextSlot_print (hf : Fast f) (cont : Bool) (hg : Fast g) :
    BinaryPrinted (fun q => nextSlot (f q) cont (g q)) := by
  cases cont
  · exact positiveChoose_print (frame_fast hf) (slot_fast hf) (lastSlot_print hf hg)
      (own_print hf) (empty_print hf)
  exact positiveChoose_print (frame_fast hf) (slot_fast hf) (lastSlot_print hf hg)
    (own_print hf) (collect_print hf hg)

theorem state_print (hf : Fast f) (cont : Bool) :
    BinaryPrinted (fun q => state (f q) cont) := by
  apply positiveTab_print (frame_fast hf) (slot_fast hf) (positiveCodes_fast hf)
  intro a b ha hb
  exact nextSlot_print (hf.comp ha) cont hb

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Forward Deck
section

/-! # Packed site addressing for the sweep from the right endpoint -/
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
variable {D E F : PMat} {M U : Words (Fin r) w} {D' E' F' : ℕ → PMat}

open CTwoBase (diag side)
variable {Q : psBand m r w} {j₀ : Fin m} {V : psM r w} {b₀ : Bool}

theorem psUnpack {Y : Fin m → Bits k} (hh : AtBits v 0 (SchurCode.pack Y)) (i : Fin m) :
    AtBits v (k*i.val) (Y i) := by
  intro j
  have hu := (hh (finProdFinEquiv (i,j))).trans (SchurCode.pack_bit Y i j)
  change v (0+(j.val+k*i.val)) = Y i j at hu
  rwa [Nat.zero_add,Nat.add_comm] at hu

theorem psPack {Y : Fin m → Bits k} (hh : ∀ i : Fin m, Reads v (A i.val) (Y i)) :
    Reads v (interleave k A) (SchurCode.pack Y) := by
  intro i
  obtain ⟨⟨j,l⟩,rfl⟩ := (finProdFinEquiv : Fin m × Fin k ≃ Fin (m*k)).surjective i
  change v (interleave k A (l.val+k*j.val)) = _
  rw [Nat.add_comm,interleave_position A j.val l.val l.isLt,hh j l]
  exact (SchurCode.pack_bit Y j l).symm

def psDeckWidth (m r w : ℕ) := m*psDataWidth r w
noncomputable def psColumn (r w i : ℕ) : ℕ → ℕ
  | 0 => psDataWidth r w*i
  | t+1 => psColumn r w i t + pmWidth r w
def psPort (r w i t : ℕ) := pmPorts (psColumn r w i t) r w

theorem psColumn_eq (r w i t : ℕ) : psColumn r w i t = psDataWidth r w*i+t*pmWidth r w := by
  induction t with
  | zero => rw [psColumn,Nat.zero_mul,Nat.add_zero]
  | succ t ih => rw [psColumn,ih,Nat.succ_mul,Nat.add_assoc]

theorem psPort_safe (hi : i<m) (ht : t<5) (hn : psDeckWidth m r w≤n) :
    PMReady n r (2*w+4) (psPort r w i t) := by
  apply (pmPorts_before _ _ _).lift
  apply le_trans _ hn
  rw [psColumn_eq,Nat.add_assoc,← Nat.succ_mul,psDeckWidth,Nat.mul_comm m]
  have he : (t+1)*pmWidth r w ≤ psDataWidth r w :=
    (Nat.mul_le_mul_right _ ht).trans (by unfold psDataWidth;omega)
  exact (Nat.add_le_add_left he _).trans
    ((Nat.mul_succ _ _).symm.trans_le (Nat.mul_le_mul_left _ hi))

structure psStored (v : ℕ → Bool) (Q : psBand m r w) (i : Fin m) : Prop where
  main : PMRead v (psPort r w i.val 0) (Q i).1
  off : PMRead v (psPort r w i.val 1) (Q i).2.1
  on : PMRead v (psPort r w i.val 2) (Q i).2.2.1
  lo : PMRead v (psPort r w i.val 3) (side Q false i)
  hi : PMRead v (psPort r w i.val 4) (side Q true i)

theorem psPort_read (hh : AtBits v 0 (psDeck Q)) (i : Fin m) : psStored v Q i := by
  obtain ⟨ha,hb⟩ := at_join.mp (psUnpack (Y:=psData Q) hh i)
  obtain ⟨hc,hd⟩ := at_join.mp hb
  obtain ⟨he,hf⟩ := at_join.mp hd
  obtain ⟨hg,hu⟩ := at_join.mp hf
  exact ⟨pmPorts_read ha,pmPorts_read hc,pmPorts_read he,pmPorts_read hg,pmPorts_read hu⟩

theorem psDeckWidth_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    Fast (fun q => psDeckWidth (l q) (f q) (e q)) := nprod hl (psDataWidth_fast hf he)

theorem psColumn_fast (hf : Fast f) (he : Fast e) (hu : Fast u) (t : ℕ) :
    Fast (fun q => psColumn (f q) (e q) (u q) t) := by
  simp only [psColumn_eq]
  exact nplus (nprod (psDataWidth_fast hf he) hu) (nprod (fast_const _) (pmWidth_fast hf he))

theorem psPort_fast (hf : Fast f) (he : Fast e) (hu : Fast u) (t : ℕ) :
    PMFast (fun q => psPort (f q) (e q) (u q) t) :=
  fun {_} hi {_} hj {_} hb => pmPorts_fast (psColumn_fast hf he hu t) hf he hi hj hb

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match Order
section

/-! # Retaining the sorted keys and permutation in the physical refinement record -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model RefineCode RefineMatch RefineKeys
open LabelConversion (Packed Tableau)
open NandCompiler (join)
open SmallCycleControl (bits)
open Tableaux (SYT Refines)
open scoped Classical
variable {n d h N : ℕ}

def psPermutation (σ : Equiv.Perm (Fin n)) : Bits (n * bits n) :=
  rfWord n (bits n) (fun i => if hi : i<n then (σ ⟨i,hi⟩).val else 0)

def psSorted (J : Tableau n d) (K : Keys n h) :
    Bits (compactCellsSize n d + n*h + n * bits n) :=
  let σ := order (sites J) K
  join (join (decodeData J) (psKeys (K ∘ σ))) (psPermutation σ)

theorem psPermutation_injective : Function.Injective (psPermutation (n := n)) := by
  intro σ τ e
  unfold psPermutation rfWord at e
  have he := congrArg Packed.data (BitCircuit.Encoding.inj e)
  apply Equiv.ext
  intro i
  apply Fin.ext
  have hσ := lt_trans (σ i).isLt (prefix_digits n)
  have hτ := lt_trans (τ i).isLt (prefix_digits n)
  simpa only [dif_pos i.isLt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hσ,Nat.mod_eq_of_lt hτ]
    using congrArg BitVec.toNat (congrFun he i)

theorem psSorted_injective (J : Tableau n d) (h : ℕ) :
    Function.Injective (psSorted J (h := h)) := by
  intro K K' e
  unfold psSorted at e
  obtain ⟨e₁,e₂⟩ := COneCoherent.join_inj e
  have eo := psPermutation_injective e₂
  have ek := psKeys_injective (COneCoherent.join_inj e₁).2
  rw [eo] at ek
  funext i
  obtain ⟨j,rfl⟩ := (order (sites J) K').surjective i
  exact congrFun ek j

theorem psPermutation_route (J : Tableau n d) (T : SYT J.1) :
    psPermutation (route J T) = rfWord n (bits n) (rfHistory n T) := by
  apply congrArg (rfWord n (bits n))
  funext i
  by_cases hi : i < n <;> simp [rfHistory,hi,route,rfIndex]

theorem psHistory_injective (J : Tableau n d) :
    Function.Injective (fun T : SYT J.1 => rfWord n (bits n) (rfHistory n T)) := by
  intro T U e
  dsimp only at e
  rw [← psPermutation_route J T,← psPermutation_route J U] at e
  apply tab_injective J.1
  rw [← route_tab J T,← route_tab J U,psPermutation_injective e]

theorem psSorted_unsort (J : Tableau n d) (T : SYT J.1) (ht : Refines J.2 T) (K : Keys n h)
    (hk : good J K) :
    psSorted J (unsort J T K) =
      join (join (decodeData J) (psKeys K)) (rfWord n (bits n) (rfHistory n T)) := by
  dsimp only [psSorted]
  rw [unsort_keys J T ht K hk,sorted_order J T ht K hk,psPermutation_route]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Lookup Pool
section

/-! # Detecting membership from the observed refinement prefix -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT Cell Refines letters content row col)
open NandCompiler (ket join)
open SchurCode (rowMajor)
open BitCircuit (code width)
open LabelConversion (Packed Tableau)
variable {n d w k m z i j r s t u N : ℕ} {v : ℕ → Bool}
variable {μ : Shape n} {G : SSYT μ d} {J : Tableau n d} {T : SYT μ} {l : Fin n}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

def stripMarks (T : SYT μ) (k t : ℕ) := stripUsed n k (rfHistory t T)

theorem stripMarks_zero (T : SYT μ) (ht : l.val ≤ t) (x : Cell μ) :
    stripMarks T l.val t (rfIndex x) = 0 ↔ l ≤ T.val x := by
  rw [stripMarks,stripUsed,stripCount_zero]
  constructor
  · intro hh
    by_contra! h
    have h' : (T.val x).val < l.val := h
    apply hh (T.val x).val (T.val x).isLt
    rw [stripPast,if_pos h',rfHistory,dif_pos ⟨(T.val x).isLt,h'.trans_le ht⟩]
    exact congrArg rfIndex (T.val.symm_apply_apply x)
  intro hx i hi he
  by_cases hu : i < l.val
  · rw [stripPast,if_pos hu,rfHistory,dif_pos ⟨hi,hu.trans_le ht⟩] at he
    rw [← rfIndex_injective he,T.val.apply_symm_apply] at hx
    exact (not_le_of_gt hu) hx
  rw [stripPast,if_neg hu] at he
  exact (rfIndex_lt x).ne he.symm

theorem stripDigit_index (G : SSYT μ d) (x : Cell μ) :
    stripDigit G (rfIndex x) = (G.val x).val := by simp [stripDigit,stripField,rfIndex]

theorem stripLess_zero (G : SSYT μ d) (T : SYT μ) (ht : l.val ≤ t) (x : Cell μ) :
    stripLess n (stripMarks T l.val t) (stripDigit G) (rfIndex x) = 0 ↔
    ∀ y : Cell μ, l ≤ T.val y → G.val x ≤ G.val y := by
  rw [stripLess,stripCount_zero]
  constructor
  · intro hh y hy
    have h₁ := hh (rfIndex y) (rfIndex_lt y)
    rw [stripMarks_zero T ht,stripDigit_index,stripDigit_index] at h₁
    exact le_of_not_gt fun h => h₁ ⟨hy,h⟩
  intro hh i hi he
  let y := rowMajor μ ⟨i,hi⟩
  have hv : rfIndex y = i := by simp [y,rfIndex]
  rw [← hv,stripMarks_zero T ht,stripDigit_index,stripDigit_index] at he
  exact (not_lt_of_ge (hh y he.1)) he.2

theorem stripMembership (hT : Refines G T) (ht : l.val ≤ t) (x : Cell μ) :
    stripMarks T l.val t (rfIndex x)=0 ∧
    stripLess n (stripMarks T l.val t) (stripDigit G) (rfIndex x)=0 ↔
    x∈StripLaw.pool G T l := by
  rw [stripMarks_zero T ht,stripLess_zero G T ht,StripLaw.mem_pool]
  have hm : Monotone (letters G) := Tuple.monotone_sort _
  have hl (y : Cell μ) (hy : l≤T.val y) : letters G l ≤ G.val y := by
    rw [← hT y]
    exact hm hy
  constructor
  · rintro ⟨hx,hh⟩
    have ha := hh (T.val.symm l) (by rw [T.val.apply_symm_apply])
    rw [← hT (T.val.symm l),T.val.apply_symm_apply] at ha
    exact ⟨hx,le_antisymm ha (hl _ hx)⟩
  rintro ⟨hx,he⟩
  exact ⟨hx,fun y hy => he.symm ▸ hl y hy⟩

def stripValue (n : ℕ) (A C R S : ℕ → ℕ) (j : ℕ) : ℤ :=
  if A j=0 ∧ C j=0 then (S j:ℤ) - (R j:ℤ) + (n:ℤ) else 0

theorem stripValue_tape (hT : Refines G T) (ht : l.val ≤ t) (hj : j<n) :
    stripValue n (stripMarks T l.val t) (stripLess n (stripMarks T l.val t) (stripDigit G))
      (stripRow μ) (stripCol μ) j = (rfTape (StripLaw.pool G T l) j:ℤ) := by
  let x := rowMajor μ ⟨j,hj⟩
  have hv : rfIndex x = j := by simp [x,rfIndex]
  rw [← hv,stripValue,rfTape_at]
  simp only [stripMembership hT ht]
  have hr : stripRow μ (rfIndex x) = (row x).val := by simp [stripRow,stripField,rfIndex]
  have hc : stripCol μ (rfIndex x) = (col x).val := by simp [stripCol,stripField,rfIndex]
  rw [hr,hc]
  split
  · unfold rfCode content; omega
  rfl

end FourierSchur.SmallUniform

end
end
