import FourierSchur.Recursion.RecursiveTransformFrontOrder
set_option Elab.async true

-- Small Uniform Chronology Alphabet Support
section

/-! # The occupied alphabet is an exact sector label of the canonical Schur transform -/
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

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

def tableauSymbols (G : SSYT s d) : Word n d := G.val ∘ SchurCode.rowMajor s
def occupiedCells (G : SSYT s d) := LabelRank.letters (tableauSymbols G)
theorem symbols_agree (l : SchurLabel n d) :
    tableauSymbols l.2.1 = LabelConversion.symbols (LabelConversion.tableau l) := rfl

theorem in_occupiedCells (G : SSYT s d) (c : Cell s) : G.val c ∈ occupiedCells G := by
  have h := LabelRank.mem_letters (tableauSymbols G) ((SchurCode.rowMajor s).symm c)
  simpa only [occupiedCells,tableauSymbols,Function.comp_apply,Equiv.apply_symm_apply] using h

theorem letters_perm (x : Word n d) (σ : Perm n) :
    LabelRank.letters (x ∘ σ) = LabelRank.letters x := by
  ext j
  simp only [LabelRank.letters,Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
  exact ⟨fun ⟨i,h⟩ => ⟨σ i,h⟩,fun ⟨i,h⟩ => ⟨σ.symm i,by rwa [Equiv.apply_symm_apply]⟩⟩

theorem letters_cells (G : SSYT s d) :
    LabelRank.letters (letters G) = occupiedCells G := by
  rw [letters,sorted,letters_perm]
  ext j
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact in_occupiedCells G _
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨Tableaux.enumerate s (SchurCode.rowMajor s i),
      Finset.mem_univ _,by rw [Function.comp_apply,Equiv.symm_apply_apply]; rfl⟩

theorem alphabet_support (P : SYT s) (h : CanonicalGT.amplitude G P x ≠ 0) :
    LabelRank.letters x = occupiedCells G := by
  unfold CanonicalGT.amplitude GateBounds.schurEntry at h
  obtain ⟨T,_,hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨g,_,hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero (mul_ne_zero_iff.mp hT).2
  have hc := (mul_ne_zero_iff.mp hg).2
  have hi : x ∘ (g⁻¹ : Perm n) = letters G := by
    by_contra hh
    exact hc (if_neg (fun e => hh e.2))
  rw [← letters_cells G,← hi,letters_perm]

theorem alphabet_zero (P : SYT s) (h : LabelRank.letters x ≠ occupiedCells G) :
    CanonicalGT.amplitude G P x = 0 := by
  by_contra hh
  exact h (alphabet_support P hh)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Rank
section

/-! # The occupied alphabet rank commutes with the positive coefficient system -/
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

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

def rankWithin (A : Finset (Fin d)) (z : Fin d) (hz : z ∈ A) : Fin A.card :=
  (A.orderIsoOfFin rfl).symm ⟨z,hz⟩

theorem unrankWithin (z : Fin d) (hz : z ∈ A) :
    A.orderEmbOfFin rfl (rankWithin A z hz) = z :=
  congrArg Subtype.val ((A.orderIsoOfFin rfl).apply_symm_apply ⟨z,hz⟩)

def restrictedWord (hx : ∀ i, x i ∈ A) : Word n A.card :=
  fun i => rankWithin A (x i) (hx i)

def restrictedGT (hG : ∀ c, G.val c ∈ A) : SSYT s A.card :=
  ⟨fun c => rankWithin A (G.val c) (hG c),
    fun a b hab => (A.orderIsoOfFin rfl).symm.monotone
      (show (⟨G.val a,hG a⟩ : A) ≤ ⟨G.val b,hG b⟩ from G.property.1 hab),
    fun a b hc hr => (A.orderIsoOfFin rfl).symm.strictMono
      (show (⟨G.val a,hG a⟩ : A) < ⟨G.val b,hG b⟩ from G.property.2 a b hc hr)⟩

theorem restore_word (hx : ∀ i, x i ∈ A) :
    (A.orderEmbOfFin rfl) ∘ restrictedWord hx = x :=
  funext fun i => unrankWithin _ (hx i)

theorem restore_GT (hG : ∀ c, G.val c ∈ A) :
    letterLift (A.orderEmbOfFin rfl).strictMono (restrictedGT hG) = G :=
  Subtype.ext (funext fun c => unrankWithin _ (hG c))

theorem strict_cast (h : m ≤ k) : StrictMono (Fin.castLE h) :=
  fun _ _ hi => hi

def rankedWord (x : Word n d) : Word n (min n d) :=
  Fin.castLE (LabelRank.card_le x) ∘ LabelRank.position x

def rankGT (G : SSYT s d) : SSYT s (min n d) :=
  letterLift (strict_cast (LabelRank.card_le (tableauSymbols G))) (restrictedGT (in_occupiedCells G))

def rankLabel (l : SchurLabel n d) : SchurLabel n (min n d) :=
  ⟨l.1,rankGT l.2.1,l.2.2⟩

theorem rankGT_symbols (G : SSYT s d) :
    tableauSymbols (rankGT G) = rankedWord (tableauSymbols G) := rfl

theorem same_sector_word (he : LabelRank.letters x = A) (hA : A.card ≤ min n d)
    (hx : ∀ i, x i ∈ A) :
    rankedWord x = Fin.castLE hA ∘ restrictedWord hx := by
  subst A
  rfl

theorem amplitude_compressed (P : SYT s) (he : LabelRank.letters x = occupiedCells G) :
    CanonicalGT.amplitude (rankGT G) P (rankedWord x) = CanonicalGT.amplitude G P x := by
  have hx : ∀ i, x i ∈ occupiedCells G := fun i => he ▸ LabelRank.mem_letters x i
  have hu := amplitude_lift ((occupiedCells G).orderEmbOfFin rfl).strictMono
    (restrictedGT (in_occupiedCells G)) P (restrictedWord hx)
  rw [restore_GT,restore_word] at hu
  rw [rankGT,same_sector_word he (LabelRank.card_le (tableauSymbols G)) hx]
  exact (amplitude_lift (strict_cast (LabelRank.card_le (tableauSymbols G)))
    (restrictedGT (in_occupiedCells G)) P (restrictedWord hx)).trans hu.symm

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Packet
section

/-! # Ranked input and output encodings retain the register of occupied letters -/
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

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

abbrev Occupation (n d : ℕ) :=
  Fin (min n d) → Bool × RoutingRecord.Word (Nat.clog 2 d)

def wordPacket (x : Word n d) : Occupation n d × Word n (min n d) :=
  (LabelRank.alphabet x,rankedWord x)

def labelPacket (l : SchurLabel n d) : Occupation n d × SchurLabel n (min n d) :=
  (LabelRank.alphabet (tableauSymbols l.2.1),rankLabel l)

theorem packet_spec (x : Word n d) (i : Fin n) :
    ((wordPacket x).1 ((wordPacket x).2 i)).1 = true ∧
      ((wordPacket x).1 ((wordPacket x).2 i)).2.val = (x i).val :=
  LabelRank.alphabet_spec x i

theorem wordPacket_injective : Function.Injective (@wordPacket n d) := by
  intro x y he
  funext i
  apply Fin.ext
  have h := (packet_spec x i).2
  rw [he] at h
  exact h.symm.trans (packet_spec y i).2

theorem decodeCellPacket {H : SSYT s d}
    (ha : LabelRank.alphabet (tableauSymbols G) = LabelRank.alphabet (tableauSymbols H))
    (hg : rankGT G = rankGT H) : G = H := by
  have hp : wordPacket (tableauSymbols G) = wordPacket (tableauSymbols H) :=
    Prod.ext ha (congrArg tableauSymbols hg)
  have hw := wordPacket_injective hp
  apply Subtype.ext
  funext c
  simpa only [tableauSymbols,Function.comp_apply,Equiv.apply_symm_apply]
    using congrFun hw ((SchurCode.rowMajor s).symm c)

theorem labelPacket_injective : Function.Injective (@labelPacket n d) := by
  rintro ⟨s,G,P⟩ ⟨t,H,Q⟩ hp
  have hs : s = t := congrArg (fun p => p.2.1) hp
  subst t
  have hg : (rankGT G,P) = (rankGT H,Q) := eq_of_heq (Sigma.mk.inj (congrArg Prod.snd hp)).2
  have h := decodeCellPacket (G:=G) (H:=H) (congrArg Prod.fst hp) (congrArg Prod.fst hg)
  have hq : P = Q := congrArg Prod.snd hg
  rw [h,hq]

theorem alphabet_eq_of_support {y : Word n d} (he : LabelRank.letters x = LabelRank.letters y) :
    LabelRank.alphabet x = LabelRank.alphabet y := by
  funext i
  unfold LabelRank.alphabet
  let code := fun A : Finset (Fin d) =>
    if h : i.val < A.card then (true,LabelRank.letter (A.orderEmbOfFin rfl ⟨i.val,h⟩))
    else (false,0)
  exact congrArg code he

theorem support_of_subpacket {y : Word n d} (he : LabelRank.alphabet x = LabelRank.alphabet y) :
    LabelRank.letters x ⊆ LabelRank.letters y := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  have h := LabelRank.alphabet_spec x i
  rw [he,LabelRank.alphabet] at h
  split at h
  · rename_i hv
    have hz : (LabelRank.letters y).orderEmbOfFin rfl
        ⟨(LabelRank.rank x i).val,hv⟩ = x i := Fin.ext h.2
    rw [← hz]
    exact (LabelRank.letters y).orderEmbOfFin_mem rfl _
  · exact Bool.false_ne_true h.1 |>.elim

theorem alphabet_eq_iff {y : Word n d} :
    LabelRank.alphabet x = LabelRank.alphabet y ↔ LabelRank.letters x = LabelRank.letters y :=
  ⟨fun h => Finset.Subset.antisymm (support_of_subpacket h) (support_of_subpacket h.symm),
    alphabet_eq_of_support⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet Isometry
section

/-! # Exact isometric bookkeeping including amplitudes at invalid packets -/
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

variable {X Y : Type} [Fintype X] [Fintype Y]

def pktPush (f : X → Y) (v : X → ℂ) (y : Y) : ℂ :=
  ∑ x, if f x = y then v x else 0

def pktMass (v : X → ℂ) : ℝ := ∑ x, Complex.normSq (v x)

theorem pktPush_at {f : X → Y} (hf : Function.Injective f) (v : X → ℂ) (x : X) :
    pktPush f v (f x) = v x := by
  simp [pktPush,hf.eq_iff]

theorem pktPush_absent {f : X → Y} (v : X → ℂ) {y : Y}
    (hy : y ∉ Finset.univ.image f) : pktPush f v y = 0 := by
  apply Finset.sum_eq_zero
  exact fun x hx => if_neg (fun e => hy (Finset.mem_image.mpr ⟨x,hx,e⟩))

theorem pktPush_mass {f : X → Y} (hf : Function.Injective f) (v : X → ℂ) :
    pktMass (pktPush f v) = pktMass v := by
  unfold pktMass
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
    (fun y _ hy => Complex.normSq_eq_zero.mpr (pktPush_absent v hy)),
    Finset.sum_image hf.injOn]
  simp only [pktPush_at hf]

theorem pktPush_unique {f : X → Y} (hf : Function.Injective f)
    {v : X → ℂ} {w : Y → ℂ} (hm : pktMass w = pktMass v)
    (ha : ∀ x, w (f x) = v x) :
    w = pktPush f v := by
  let S := Finset.univ.image f
  have hs : ∑ y ∈ S, Complex.normSq (w y) = pktMass w := by
    rw [hm,Finset.sum_image hf.injOn]
    simp only [ha,pktMass]
  funext y
  by_cases hy : y ∈ S
  · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    rw [pktPush_at hf,ha]
  rw [pktPush_absent v hy,← Complex.normSq_eq_zero]
  have hb := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (insert y S))
    (f:=fun z => Complex.normSq (w z)) (fun _ _ _ => Complex.normSq_nonneg _)
  rw [Finset.sum_insert hy,hs] at hb
  change Complex.normSq (w y) + pktMass w ≤ pktMass w at hb
  exact le_antisymm (by linarith only [hb]) (Complex.normSq_nonneg _)

theorem pktMass_schur {d : ℕ} (v : Tableaux.Word n d → ℂ) :
    pktMass (Canonical.transform v) = pktMass v := by
  apply Complex.ofReal_injective
  simpa only [pktMass,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,Coset.ip]
    using Canonical.inner v v

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Coherent
section

/-! # Coherent compression through a single smaller-alphabet Schur transform -/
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

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

theorem packet_sum {X Y Z : Type} [Fintype X] [Fintype Z]
    (f : X → Y × Z) (v : X → ℂ) (a : Y) (w : Z → ℂ) :
    (∑ z, w z * pktPush f v (a,z)) =
      ∑ x, if (f x).1 = a then w (f x).2 * v x else 0 := by
  simp only [pktPush,Finset.mul_sum,mul_ite_zero,Prod.ext_iff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : (f x).1 = a
  · simp [h]
  · simp [h]

def packetSchur {B : Type} (v : B × Word n d → ℂ) (p : B × SchurLabel n d) :=
  Canonical.transform (fun x => v (p.1,x)) p.2

theorem packetSchur_mass {B : Type} [Fintype B] (v : B × Word n d → ℂ) :
    pktMass (packetSchur v) = pktMass v := by
  unfold pktMass
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => pktMass_schur (fun x => v (a,x))

theorem packetSchur_entry (v : Word n d → ℂ) (l : SchurLabel n d) :
    packetSchur (pktPush wordPacket v) (labelPacket l) = Canonical.transform v l := by
  unfold packetSchur
  rw [← Canonical.coefficients,← Canonical.coefficients v,packet_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : LabelRank.letters y = occupiedCells l.2.1
  · rw [if_pos (show (wordPacket y).1 = (labelPacket l).1 from alphabet_eq_of_support h)]
    exact congrArg (fun a : ℝ => (a : ℂ) * v y) (amplitude_compressed l.2.2 h)
  · have he : (wordPacket y).1 ≠ (labelPacket l).1 := fun hp => h (alphabet_eq_iff.mp hp)
    rw [if_neg he]
    change 0 = (CanonicalGT.amplitude l.2.1 l.2.2 y : ℂ) * v y
    rw [alphabet_zero l.2.2 h,Complex.ofReal_zero,zero_mul]

theorem coherent_alphabet_compression (v : Word n d → ℂ) :
    packetSchur (pktPush wordPacket v) = pktPush labelPacket (Canonical.transform v) :=
  pktPush_unique labelPacket_injective
    (by rw [packetSchur_mass,pktPush_mass wordPacket_injective,pktMass_schur])
    (packetSchur_entry v)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Resize
section

/-! # Reversible rank width changes with a total decoder for unused binary words -/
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

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

open LabelConversion (digits Index Packed)
open BitCircuit (HasCost code width Encoding)
open RoutingCircuit (From)

def sliceRank (n d : ℕ) (x : Index n) : RoutingRecord.Word (Nat.clog 2 (min n d)) :=
  ⟨x.val % _,Nat.mod_lt _ (by positivity)⟩

def extendRank (n d : ℕ) (x : Fin (min n d)) : Index n :=
  ⟨x.val,(x.isLt.trans_le (min_le_left _ _)).trans (LabelConversion.fits n)⟩

theorem sliceRank_cost (n d : ℕ) : HasCost (sliceRank n d) 0 := by
  apply HasCost.rewire (fun i => ⟨i.val,by
    rw [SortedJoin.width_word (digits n)]
    exact (i.isLt.trans_eq (SortedJoin.width_word _)).trans_le
      (Nat.clog_mono_right _ ((min_le_left n d).trans (Nat.le_succ n)))⟩)
  intro x
  funext i
  rw [Function.comp_apply,SortedJoin.code_word,SortedJoin.code_word]
  simp only [sliceRank,Nat.testBit_mod_two_pow,i.isLt.trans_eq (SortedJoin.width_word _),
    decide_true,Bool.true_and]

theorem extendRank_cost (n d : ℕ) : HasCost (extendRank n d) (digits n*2) := by
  apply PrefixCircuit.assemble
  refine From.weaken (s:=width (Index n)*2) (From.tab ?_) (by rw [SortedJoin.width_word])
  intro i
  by_cases hi : i.val < Nat.clog 2 (min n d)
  · have h := (From.self (fun x : Fin (min n d) => x)).bit ⟨i.val,hi⟩
    simp only [LabelRankBits.code_fin] at h
    simp only [SortedJoin.code_word,extendRank]
    exact h.weaken (by omega)
  · have he (x : Fin (min n d)) : code (extendRank n d x) i = false := by
      rw [SortedJoin.code_word]
      exact Nat.testBit_lt_two_pow (x.isLt.trans_le
        ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
          (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi))))
    simp_rw [he]
    exact LabelRankBits.const _ _

def rankDecoder (h : 0 < min n d) (x : Index n) :=
  LabelRankBits.narrow h (sliceRank n d x)

theorem rankDecoder_cost (h : 0 < min n d) :
    HasCost (rankDecoder h) (7*digits n+9) := by
  refine ((LabelRankBits.narrow_cost h).comp (sliceRank_cost n d)).mono ?_
  have : Nat.clog 2 (min n d) ≤ digits n :=
    Nat.clog_mono_right _ ((min_le_left n d).trans (Nat.le_succ n))
  omega

theorem rankDecoder_correct (h : 0 < min n d) (y : Word n d) (i : Fin n) :
    rankDecoder h (LabelRank.rank y i) = rankedWord y i := by
  have he : sliceRank n d (LabelRank.rank y i) = LabelRankBits.widen (rankedWord y i) :=
    Fin.ext (Nat.mod_eq_of_lt ((LabelRank.rank_lt y i).trans_le (Nat.le_pow_clog (by decide) _)))
  rw [rankDecoder,he,LabelRankBits.narrow_widen]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Wires
section

/-! # Padded binary input routed to occupied records and true min(n,d)-ary letters -/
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

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

open LabelConversion (digits Index Packed)
open BitCircuit (HasCost code width Encoding)
open RoutingCircuit (From)

open LabelConversion (AlphabetEntry pack_cost_zero unpack_cost_zero fullInput cellInput tableau raw)
open NandCompiler (ket join)
abbrev Ledger (n d : ℕ) := Packed (min n d) (AlphabetEntry d)

def rankReady (x : Word n d) : Ledger n d × Word n (min n d) :=
  (⟨(wordPacket x).1⟩,(wordPacket x).2)

def rankForwardCost (n d : ℕ) := 2*LabelRank.budget n d + n*(7*digits n+9)
def rankReverseCost (n d : ℕ) := LabelRank.budget n d + n*(digits n*2)

theorem rankForward (hn : 2≤n) (hd : 2≤d) :
    From (fun x : Word n d => x) rankReady (rankForwardCost n d) := by
  have hp : 0 < min n d := by omega
  let z := fun x : Word n d => (LabelRank.alphabet x, LabelRank.rank x)
  have h := From.self z
  have ht : From z rankedWord (n*(7*digits n+9)) := by
    apply From.tab
    intro i
    have hg := (h.snd.get i).map (rankDecoder_cost hp)
    simp only [z,rankDecoder_correct] at hg
    exact hg.weaken (by omega)
  have hh := (h.fst.map (pack_cost_zero _ _)).pair ht
  exact ((LabelRank.forward n d hn hd).trans hh).weaken (by unfold rankForwardCost; omega)

theorem rankReverse (hn : 2≤n) (hd : 2≤d) :
    From rankReady (fun x : Word n d => x) (rankReverseCost n d) := by
  have h := From.self (@rankReady n d)
  have ht : From rankReady (fun x : Word n d => LabelRank.rank x) (n*(digits n*2)) := by
    apply From.tab
    intro i
    exact ((h.snd.get i).map (extendRank_cost n d)).weaken (by omega)
  have hh := (h.fst.map (unpack_cost_zero _ _)).pair ht
  exact (hh.trans (LabelRank.backward n d hn hd)).weaken (by unfold rankReverseCost; omega)

def digitInput (x : Word n d) : Packed n (Fin d) := ⟨x⟩

def digitCompressed (x : Word n d) : Ledger n d × Packed n (Fin (min n d)) :=
  ((rankReady x).1,digitInput (rankedWord x))

theorem digits_forward (hn : 2≤n) (hd : 2≤d) :
    From (@digitInput n d) digitCompressed (rankForwardCost n d) := by
  have h := From.self (@rankReady n d)
  have hh := h.fst.pair (h.snd.map (pack_cost_zero _ _))
  have hf := ((From.self (@digitInput n d)).map (unpack_cost_zero n _)).trans (rankForward hn hd)
  exact (hf.trans hh).weaken (by omega)

theorem digits_reverse (hn : 2≤n) (hd : 2≤d) :
    From (@digitCompressed n d) digitInput (rankReverseCost n d) := by
  have h := From.self (@digitCompressed n d)
  have hh := h.fst.pair (h.snd.map (unpack_cost_zero _ _))
  exact ((hh.trans (rankReverse hn hd)).map (pack_cost_zero _ _)).weaken (by omega)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Label Wires
section

/-! # Routing the compact output and leaving both cell lists in their original order -/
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

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

open LabelConversion (digits Index Packed)
open BitCircuit (HasCost code width Encoding)
open RoutingCircuit (From)

open LabelConversion (AlphabetEntry pack_cost_zero unpack_cost_zero fullInput cellInput tableau raw)
open NandCompiler (ket join)

def rawLabel (l : SchurLabel n d) := raw (tableau l)
def addresses (l : SchurLabel n d) (i : Fin n) := (rawLabel l i).1
def splitLabel (l : SchurLabel n d) := (addresses l,tableauSymbols l.2.1,LabelConversion.standard l)

theorem splitLabel_cost (n d : ℕ) : From (@fullInput n d) splitLabel 0 := by
  have h := From.self (@fullInput n d)
  have hr : From (@fullInput n d) rawLabel 0 := h.fst.map (unpack_cost_zero _ _)
  have ha : From (@fullInput n d) addresses 0 := From.wires fun i => (hr.get i).fst
  have hw : From (@fullInput n d) (fun l => tableauSymbols l.2.1) 0 :=
    From.wires fun i => (hr.get i).snd
  exact ha.pair (hw.pair h.snd)

theorem fuseLabel_cost (n d : ℕ) : From (@splitLabel n d) fullInput 0 := by
  have h := From.self (@splitLabel n d)
  have hr : From (@splitLabel n d) rawLabel 0 :=
    From.wires fun i => (h.fst.get i).pair (h.snd.fst.get i)
  exact (hr.map (pack_cost_zero _ _)).pair h.snd.snd

def labelCompressed (l : SchurLabel n d) :=
  ((rankReady (tableauSymbols l.2.1)).1,fullInput (rankLabel l))

theorem labels_forward (hn : 2≤n) (hd : 2≤d) :
    From (@fullInput n d) labelCompressed (2*rankForwardCost n d) := by
  have h := splitLabel_cost n d
  have hp := h.snd.fst.trans ((rankForward hn hd).restrict
    (fun l : SchurLabel n d => tableauSymbols l.2.1))
  have hr := (h.fst.pair (hp.snd.pair h.snd.snd)).trans
    ((fuseLabel_cost n (min n d)).restrict rankLabel)
  exact (hp.fst.pair hr).weaken (by omega)

theorem labels_reverse (hn : 2≤n) (hd : 2≤d) :
    From (@labelCompressed n d) fullInput (rankReverseCost n d) := by
  have h := From.self (@labelCompressed n d)
  have hh := h.snd.trans ((splitLabel_cost n (min n d)).restrict rankLabel)
  have hp := (h.fst.pair hh.snd.fst).trans
    ((rankReverse hn hd).restrict (fun l : SchurLabel n d => tableauSymbols l.2.1))
  exact ((hh.fst.pair (hp.pair hh.snd.snd)).trans (fuseLabel_cost n d)).weaken (by omega)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Padding
section

/-! # Lifting the reversible packet conversions to the exact leading-wire encodings -/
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

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

open LabelConversion (digits Index Packed)
open BitCircuit (HasCost code width Encoding)
open RoutingCircuit (From)

open LabelConversion (AlphabetEntry pack_cost_zero unpack_cost_zero fullInput cellInput tableau raw)
open NandCompiler (ket join)

open RectShift (front Move)
open SchurCode (wires input output)

def ledgerBits (a : Occupation n d) : Bits (width (Ledger n d)) := code (Packed.mk a)

def physicalWord (x : Word n d) :=
  join (ledgerBits (wordPacket x).1) (input (wordPacket x).2)

def physicalLabel (l : SchurLabel n d) :=
  join (ledgerBits (labelPacket l).1) (output (labelPacket l).2)

theorem digitPad (x : Word n d) :
    ReachPad (SchurCode.word_fits n d) (ket (code (digitInput x))) = ket (input x) := by
  have he : code (digitInput x) = SchurCode.pack (fun i => SchurCode.binary (x i)) := by
    change SchurCode.pack (fun i => code (x i)) = _
    simp only [LabelConversion.code_fin]
    rfl
  exact (congrArg (fun t => ReachPad (SchurCode.word_fits n d) (ket t)) he).trans
    (ReachPad_ket (SchurCode.word_fits n d) (SchurCode.pack (fun i => SchurCode.binary (x i))))

theorem digitReach (n d : ℕ) :
    Reach (fun x : Word n d => ket (code (digitInput x)))
      (fun x => ket (input x)) (wires n d) :=
  ⟨wires n d,SchurCode.word_fits n d,le_rfl,Nat.le_add_left ..,Nat.le_add_right ..,[],
    Nat.zero_le _,fun x => by rw [ReachPad_self]; exact digitPad x⟩

theorem compressedDigits_code (x : Word n d) :
    code (digitCompressed x) =
      join (ledgerBits (wordPacket x).1) (code (digitInput (wordPacket x).2)) :=
  pair_join _ _

theorem compressedLabels_code (l : SchurLabel n d) :
    code (labelCompressed l) = physicalLabel l := by
  unfold labelCompressed
  rw [pair_join,LabelConversion.full_input_bits]
  rfl

abbrev ledgerEntryCost (n d : ℕ) :=
  wires n d + (192*(rankForwardCost n d+rankReverseCost n d) +
    3*(width (Packed n (Fin d))+width (Ledger n d × Packed n (Fin (min n d))))) +
      wires n (min n d)

abbrev ledgerExitCost (n d : ℕ) :=
  192*(2*rankForwardCost n d+rankReverseCost n d) +
    3*(wires n d + (width (Ledger n d)+wires n (min n d)))

theorem packetWordReach (hn : 2≤n) (hd : 2≤d) :
    Reach (fun x : Word n d => ket (input x)) (fun x => ket (physicalWord x))
      (ledgerEntryCost n d) := by
  have h := Reach.of_from (digits_forward hn hd) (digits_reverse hn hd)
  simp only [compressedDigits_code] at h
  have ht := ((digitReach n (min n d)).reindex (@rankedWord n d)).left
    (fun x => ledgerBits (wordPacket x).1)
  simp only [ShuffleLift.slot_ket,GridFlagAux.pack_turn] at ht
  exact ((digitReach n d).symm.trans h).trans ht

theorem packetLabelReach (hn : 2≤n) (hd : 2≤d) :
    Reach (fun l : SchurLabel n d => ket (output l)) (fun l => ket (physicalLabel l))
      (ledgerExitCost n d) := by
  have h := Reach.of_from (labels_forward hn hd) (labels_reverse hn hd)
  simp only [LabelConversion.full_input_bits,compressedLabels_code] at h
  exact h

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Basis
section

/-! # Physical columns of the canonical positive Schur basis change -/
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

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

open LabelConversion (digits Index Packed)
open BitCircuit (HasCost code width Encoding)
open RoutingCircuit (From)

open LabelConversion (AlphabetEntry pack_cost_zero unpack_cost_zero fullInput cellInput tableau raw)
open NandCompiler (ket join)

open RectShift (front Move)
open SchurCode (wires input output)

open GateBounds (schur load)
variable {δ g : ℝ}

def packetAmp (x : Word n d) (l : SchurLabel n d) : ℂ :=
  CanonicalGT.amplitude l.2.1 l.2.2 x

def columnSchur (x : Word n d) : Space (wires n d) :=
  ∑ l, packetAmp x l • ket (output l)

theorem packet_superposed (v : Word n d → ℂ) :
    (∑ x, v x • columnSchur x) = load (SchurCode.code n d).output (Canonical.transform v) := by
  rw [SignPost.load_eq]
  simp only [columnSchur,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Canonical.coefficients,Finset.sum_smul]
  exact Finset.sum_congr rfl fun x _ =>
    congrArg (fun a : ℂ => a • ket (output l)) (mul_comm (v x) (packetAmp x l))

theorem packet_source (v : Word n d → ℂ) :
    (∑ x, v x • ket (input x)) = load (SchurCode.code n d).input v :=
  (SignPost.load_eq (SchurCode.code n d).input v).symm

theorem packet_source_norm (v : Word n d → ℂ) :
    ‖∑ x, v x • ket (input x)‖^2 = ∑ x, ‖v x‖^2 := by
  rw [packet_source]
  exact SchurCode.load_norm_sq (SchurCode.code n d).input v

theorem packet_column_norm (v : Word n d → ℂ) :
    ‖∑ x, v x • columnSchur x‖^2 = ∑ x, ‖v x‖^2 := by
  rw [packet_superposed]
  refine Eq.trans ?_ (SchurCode.load_norm_sq (SchurCode.code n d).input v)
  change ‖load (SchurCode.code n d).output (Canonical.transform v)‖^2 = _
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),norm_sq_eq_re_inner (𝕜:=ℂ),Physical.load_inner,
    Physical.load_inner,Canonical.inner]

theorem packet_valid (v : Word n d → ℂ) :
    (schur Main.data n d).valid (∑ x, v x • ket (input x)) (∑ x, v x • columnSchur x) := by
  exact ⟨v,packet_source v,(packet_superposed v).trans
    (congrArg (load (SchurCode.code n d).output) (funext (Canonical.coefficients v)).symm)⟩

theorem packet_move (h : (schur Main.data n d).has g δ) :
    Move (fun x : Word n d => ket (input x)) columnSchur g δ := by
  apply RectShift.normalized packet_source_norm packet_column_norm
  obtain ⟨a,U,hU,h⟩ := h
  refine ⟨wires n d+a,Nat.le_add_right ..,Nat.le_add_right ..,U,hU,?_⟩
  intro v
  rw [ReachPad_add]
  exact h _ _ (packet_valid v.val)
    ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      ((packet_source_norm v.val).trans (v.property.trans (one_pow 2).symm)))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Action
section

/-! # The smaller Schur transform on each physical compressed basis vector -/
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

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

open LabelConversion (digits Index Packed)
open BitCircuit (HasCost code width Encoding)
open RoutingCircuit (From)

open LabelConversion (AlphabetEntry pack_cost_zero unpack_cost_zero fullInput cellInput tableau raw)
open NandCompiler (ket join)

open RectShift (front Move)
open SchurCode (wires input output)

open GateBounds (schur load)
variable {δ g : ℝ}

def singletonCoeff {X : Type} (x y : X) : ℂ := if x = y then 1 else 0

theorem pktPush_singleton {X Y : Type} [Fintype X] (f : X → Y) (x : X) :
    pktPush f (singletonCoeff x) = singletonCoeff (f x) := by
  funext y
  unfold pktPush
  rw [Finset.sum_eq_single x]
  · simp [singletonCoeff]
  · intro z _ hz
    simp [singletonCoeff,Ne.symm hz]
  · simp

theorem transform_singleton (x : Word n d) :
    Canonical.transform (singletonCoeff x) = packetAmp x := by
  funext l
  rw [← Canonical.coefficients]
  simp only [singletonCoeff,mul_ite_zero,mul_one,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rfl

theorem compressed_singleton (x : Word n d)
    (p : Occupation n d × SchurLabel n (min n d)) :
    pktPush labelPacket (packetAmp x) p =
      if (wordPacket x).1 = p.1 then packetAmp (wordPacket x).2 p.2 else 0 := by
  rw [← transform_singleton,← coherent_alphabet_compression,pktPush_singleton,packetSchur]
  by_cases h : (wordPacket x).1 = p.1
  · rw [if_pos h,← transform_singleton]
    congr 2
    funext y
    simp [singletonCoeff,Prod.ext_iff,h]
  · rw [if_neg h,← Canonical.coefficients]
    simp [singletonCoeff,Prod.ext_iff,h]

theorem pktPush_sum {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → Y) (v : X → ℂ) (w : Y → Space m) :
    (∑ y, pktPush f v y • w y) = ∑ x, v x • w (f x) := by
  simp only [pktPush,Finset.sum_smul]
  rw [Finset.sum_comm]
  simp [ite_smul]

theorem packet_basis_action (x : Word n d) :
    (∑ l, packetAmp x l • ket (physicalLabel l)) =
      RectShift.front (ledgerBits (wordPacket x).1) (columnSchur (wordPacket x).2) := by
  let state := fun p : Occupation n d × SchurLabel n (min n d) =>
    ket (join (ledgerBits p.1) (output p.2))
  refine (pktPush_sum labelPacket (packetAmp x) state).symm.trans ?_
  rw [Fintype.sum_prod_type]
  simp only [compressed_singleton,ite_smul,zero_smul,state,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,columnSchur]
  simp only [RectShift.front,map_sum,map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn]
  rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Circuit
section

/-! # A single smaller Schur circuit between the two reversible packet routes -/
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

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

open LabelConversion (digits Index Packed)
open BitCircuit (HasCost code width Encoding)
open RoutingCircuit (From)

open LabelConversion (AlphabetEntry pack_cost_zero unpack_cost_zero fullInput cellInput tableau raw)
open NandCompiler (ket join)

open RectShift (front Move)
open SchurCode (wires input output)

open GateBounds (schur load)
variable {δ g : ℝ}

theorem packet_valid_expand {v w : Space (wires n d)}
    (h : (schur Main.data n d).valid v w) :
    ∃ a : Word n d → ℂ, v = ∑ x, a x • ket (input x) ∧ w = ∑ x, a x • columnSchur x := by
  obtain ⟨a,ha,hb⟩ := h
  exact ⟨a,ha.trans (packet_source a).symm,hb.trans
    ((congrArg (load (SchurCode.code n d).output) (funext (Canonical.coefficients a))).trans
      (packet_superposed a).symm)⟩

theorem packet_both (h : Move (fun x : Word n d => ket (input x)) columnSchur g δ) :
    (schur Main.data n d).both g δ := by
  apply GateBounds.reverse
  obtain ⟨N,hx,hy,c,hc,he⟩ := h.circuit
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hx
  refine ⟨a,c,hc,?_⟩
  intro v w hv hu
  obtain ⟨b,rfl,rfl⟩ := packet_valid_expand hv
  have hb := he (fun x => x) b
  have hu' : ‖∑ x, b x • ket (input x)‖ = 1 := hu
  rw [ReachPad_add,hu',mul_one] at hb
  exact hb

theorem packet_operation (hd : 0≤δ) (h : (schur Main.data n (min n d)).has g δ) :
    Move (fun x : Word n d => ket (physicalWord x))
      (fun x => ∑ l, packetAmp x l • ket (physicalLabel l)) g δ := by
  have hu := ((packet_move h).reindex (@rankedWord n d)).left hd
    (fun x => ledgerBits (wordPacket x).1)
  simp only [RectShift.front_ket] at hu
  simp only [packet_basis_action]
  exact hu

theorem packet_lift (hn : 2≤n) (hd : 2≤d) (he : 0≤δ)
    (h : (schur Main.data n (min n d)).has g δ) :
    (schur Main.data n d).both (↑(ledgerEntryCost n d)+g+↑(ledgerExitCost n d)) δ := by
  have hf := RectShift.exact_move (packetWordReach hn hd)
  have hg := @Move.superpose _ (Word n d) _ _ _ _ _ _
    (RectShift.exact_move (packetLabelReach hn hd)).symm
    (fun _ => SchurLabel n d) (fun _ => inferInstance) (fun _ l => l) packetAmp
  have h₁ := (hf.trans (packet_operation he h)).trans hg
  rw [zero_add,add_zero] at h₁
  exact packet_both h₁

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Cost
section

/-! # Linear occupied-alphabet gate and scratch overhead independent of the row cutoff -/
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

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

open LabelConversion (digits Index Packed)
open BitCircuit (HasCost code width Encoding)
open RoutingCircuit (From)

open LabelConversion (AlphabetEntry pack_cost_zero unpack_cost_zero fullInput cellInput tableau raw)
open NandCompiler (ket join)

open RectShift (front Move)
open SchurCode (wires input output)

open GateBounds (schur load)
variable {δ g : ℝ}

def packetVolume (n d : ℕ) := n * Nat.clog 2 d * (digits n)^4
def packetCharge (n d : ℕ) := 400000000000 * packetVolume n d

theorem ledgerWidth (n d : ℕ) :
    width (Ledger n d) = min n d*(1+Nat.clog 2 d) := by
  rw [LabelConversion.packed_width,BitCircuit.width_product,SortedJoin.width_word]
  rfl

theorem packet_counts (hn : 2≤n) (hd : 2≤d) :
    n * Nat.clog 2 d ≤ packetVolume n d ∧ n * digits n ≤ packetVolume n d ∧
      n ≤ packetVolume n d := by
  have ha : 1≤digits n := LabelConversion.dig_pos hn
  have hb : 1≤Nat.clog 2 d := Nat.clog_pos (by decide) hd
  have hu : digits n ≤ (digits n)^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right ha (show 1≤(4:ℕ) by decide)
  have h := Nat.le_mul_of_pos_right n hb
  have h₁ : n * Nat.clog 2 d ≤ packetVolume n d :=
    Nat.le_mul_of_pos_right _ (ha.trans hu)
  exact ⟨h₁,Nat.mul_le_mul h hu,h.trans h₁⟩

theorem packet_hardware (hn : 2≤n) (hd : 2≤d) :
    wires n d ≤ 5*packetVolume n d ∧ wires n (min n d) ≤ 5*packetVolume n d ∧
      width (Ledger n d) ≤ 2*packetVolume n d ∧
      width (Packed n (Fin d)) + width (Ledger n d × Packed n (Fin (min n d))) ≤
        4*packetVolume n d := by
  obtain ⟨ha,hb,hc⟩ := packet_counts hn hd
  have h₁ := (Nat.mul_le_mul_left n (Nat.clog_mono_right 2 (min_le_right n d))).trans ha
  have h₂ := (Nat.mul_le_mul_left n (Nat.clog_mono_right 2 (Nat.le_succ n))).trans hb
  have ht : width (Ledger n d) ≤ 2*packetVolume n d := by
    rw [ledgerWidth]
    refine (Nat.mul_le_mul_right _ (min_le_left _ _)).trans ?_
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have wf (k : ℕ) : width (Packed n (Fin k)) = n*Nat.clog 2 k := rfl
  rw [BitCircuit.width_product,wf,wf]
  simp only [wires,GateBounds.bits,Nat.mul_add]
  omega

theorem packet_cost (hn : 2≤n) (hd : 2≤d) :
    ledgerEntryCost n d + ledgerExitCost n d ≤ packetCharge n d := by
  obtain ⟨_,hb,hc⟩ := packet_counts hn hd
  obtain ⟨h₁,h₂,h₃,h₄⟩ := packet_hardware hn hd
  have ht : LabelRank.budget n d ≤ 200000000 * packetVolume n d :=
    (LabelRank.budget_linear n d hn hd).trans_eq (by unfold packetVolume digits; ring)
  have hs : n * (7*digits n + 9) ≤ 16*packetVolume n d := by
    rw [Nat.mul_add,Nat.mul_left_comm]
    omega
  have hh : n * (digits n * 2) ≤ 2*packetVolume n d := by
    rw [← Nat.mul_assoc]
    omega
  unfold ledgerEntryCost ledgerExitCost rankForwardCost rankReverseCost packetCharge
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Rate
section

/-! # A single bound for rank compression, restoration and both native label conversions -/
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

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

open LabelConversion (digits Index Packed)
open BitCircuit (HasCost code width Encoding)
open RoutingCircuit (From)

open LabelConversion (AlphabetEntry pack_cost_zero unpack_cost_zero fullInput cellInput tableau raw)
open NandCompiler (ket join)

open RectShift (front Move)
open SchurCode (wires input output)

open GateBounds (schur load)
variable {δ g : ℝ}

variable {ε β K L : ℝ}

def packetBenchmark (n d : ℕ) : ℝ := (n:ℝ)^2 * Real.sqrt n + n * Nat.clog 2 d

theorem packet_overheads (hn : 2≤n) (hd : 2≤d) :
    ledgerEntryCost n d + ledgerExitCost n d + comparisonOrder n d ≤
      100000000000000 * (n^2+n*Nat.clog 2 d) * (digits n)^4 := by
  have h₁ : (min n d)^2 ≤ n^2 := Nat.pow_le_pow_left (min_le_left n d) _
  have h₂ : n*min n d ≤ n^2 := by
    rw [sq]
    exact Nat.mul_le_mul_left _ (min_le_left _ _)
  have h₃ : Nat.clog 2 n ≤ digits n := Nat.clog_mono_right 2 (Nat.le_succ n)
  have ht : comparisonOrder n d ≤
      48000000003300 * (n^2+n^2+n*Nat.clog 2 d) * (digits n)^4 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add h₁ h₂) _))
      (Nat.pow_le_pow_left h₃ _)
  refine (Nat.add_le_add (packet_cost hn hd) ht).trans ?_
  unfold packetCharge packetVolume
  ring_nf
  omega

theorem packet_digits (hn : 2≤n) (he : 0<ε) (hu : ε≤1/10) :
    (digits n:ℝ) ≤ 4 * Real.log (n/ε) := by
  have hh := Krovi.alphabet (show (0:ℝ)<1 by norm_num) hn hn he hu (by rw [Real.rpow_one])
  norm_num at hh
  have h₁ : (Nat.clog 2 n:ℝ) ≤ 3 * Real.log (n/ε) := hh
  have h₂ := (Krovi.logarithm hn he hu).1
  have h₃ : (digits n:ℝ) ≤ (Nat.clog 2 n:ℝ)+1 := by
    exact_mod_cast (show digits n ≤ Nat.clog 2 n+1 from SmallRows.digits_le n)
  linarith only [h₁,h₂,h₃]

theorem packet_benchmark_bound (hn : 2≤n) (d : ℕ) :
    (n:ℝ)^2 + n * Nat.clog 2 d ≤ packetBenchmark n d :=
  add_le_add (le_mul_of_one_le_right (sq_nonneg _)
    (Real.one_le_sqrt.mpr (by exact_mod_cast (show 1≤n by omega)))) le_rfl

theorem packet_overhead_rate (hn : 2≤n) (hd : 2≤d) (he : 0<ε) (hu : ε≤1/10) :
    (ledgerEntryCost n d:ℝ)+ledgerExitCost n d+comparisonOrder n d ≤
      25600000000000000 * packetBenchmark n d * Real.log (n/ε)^4 := by
  have h : (ledgerEntryCost n d:ℝ)+ledgerExitCost n d+comparisonOrder n d ≤
      100000000000000 * ((n:ℝ)^2+n*Nat.clog 2 d) * (digits n:ℝ)^4 := by
    exact_mod_cast packet_overheads hn hd
  have hp : 0 ≤ packetBenchmark n d := by unfold packetBenchmark; positivity
  exact h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (packet_benchmark_bound hn d)
    (by positivity)) (pow_le_pow_left₀ (by positivity) (packet_digits hn he hu) 4)
    (by positivity) (by positivity)).trans_eq (by ring))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Comparison
section

/-! # Uniform-in-d gate bound for full Schur via actual compression and the RRZ block -/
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

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

open LabelConversion (digits Index Packed)
open BitCircuit (HasCost code width Encoding)
open RoutingCircuit (From)

open LabelConversion (AlphabetEntry pack_cost_zero unpack_cost_zero fullInput cellInput tableau raw)
open NandCompiler (ket join)

open RectShift (front Move)
open SchurCode (wires input output)

open GateBounds (schur load)
variable {δ g : ℝ}

variable {ε β K L : ℝ}

theorem packet_combined_rate (hn : 2≤n) (hd : 2≤d) (he : 0<ε) (hu : ε≤1/10)
    (hK : 0<K) (p : ℕ) :
    (ledgerEntryCost n d:ℝ) + K*(n:ℝ)^2*Real.sqrt n*Real.log (n/ε)^p +
      ledgerExitCost n d + comparisonOrder n d ≤
      (K+25600000000000000) * packetBenchmark n d * Real.log (n/ε)^(p+4) := by
  have h := packet_overhead_rate hn hd he hu
  have hL := (Krovi.logarithm hn he hu).1
  have hp := zero_lt_one.trans_le hL
  have hs : (n:ℝ)^2 * Real.sqrt n ≤ packetBenchmark n d :=
    le_add_of_nonneg_right (by positivity)
  have hb : 0 ≤ packetBenchmark n d := (show 0 ≤ (n:ℝ)^2 * Real.sqrt n by positivity).trans hs
  have h₁ := pow_le_pow_right₀ hL (Nat.le_add_right p 4)
  have h₂ := pow_le_pow_right₀ hL (Nat.le_add_left 4 p)
  calc
    _ ≤ K*((n:ℝ)^2*Real.sqrt n)*Real.log (n/ε)^p +
        25600000000000000 * packetBenchmark n d * Real.log (n/ε)^4 := by linarith only [h]
    _ ≤ K*packetBenchmark n d*Real.log (n/ε)^(p+4) +
        25600000000000000 * packetBenchmark n d * Real.log (n/ε)^(p+4) := by gcongr
    _ = _ := by ring

theorem all_alphabets_schur :
    ∃ K : ℝ, 0<K ∧ ∃ p : ℕ, ∀ (n d : ℕ) (ε : ℝ) (hn : 2≤n) (hd : 2≤d),
      0<ε → ε≤1/10 →
      (schur Main.data n d).both (K*packetBenchmark n d*Real.log (n/ε)^p) (ε/2) ∧
        OccupiedBound hn hd (K*packetBenchmark n d*Real.log (n/ε)^p) ε := by
  obtain ⟨K,hK,p,h⟩ := Krovi.replacement_schur (show (0:ℝ)<1 by norm_num)
  refine ⟨K+25600000000000000,by positivity,p+4,?_⟩
  intro n d ε hn hd he hu
  have hr : 2≤min n d := by omega
  have hh : ((min n d:ℕ):ℝ) ≤ (n:ℝ)^(1:ℝ) := by
    rw [Real.rpow_one]
    exact_mod_cast min_le_left n d
  obtain ⟨a,C,hC,_,hg,_⟩ := h n (min n d) ε hn hr hh he hu
  have ht := packet_lift hn hd (show 0≤ε/2 by positivity)
    (Bridge.schur_iff.mpr ⟨a,C,hg,hC⟩)
  have hb := packet_combined_rate hn hd he hu hK p
  refine ⟨?_,(from_compact hn hd he.le ht).mono hb⟩
  obtain ⟨b,U,hU,hu⟩ := ht
  exact ⟨b,U,(hU.trans (le_add_of_nonneg_right (by positivity))).trans hb,hu⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Restore Bank
section

/-! # Exact inverse stable routing by a second generated sort on the original indices -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

def WordBank (v : ℕ → Bool) {m w : ℕ} (A : DataBank) (y : Fin m → Word w) :=
  ∀ i : Fin m, Encodes v w (A i.val) (y i).val

theorem shrink_bank (h : Available n m w A) (hw : t ≤ w) : Available n m t A :=
  fun i hi j hj => h i hi j (hj.trans_le hw)

theorem lift_bank (h : Available n m w A) (hn : n ≤ t) : Available t m w A :=
  fun i hi => (h i hi).weaken hn

theorem stable_ranges (h : Available n m (packedSize a b m+1) A) :
    Available n m b A ∧ Available n m (bits (m+1)) (placeBank b A) ∧
      Available n m a (keyBank b m A) := by
  unfold packedSize at h
  exact ⟨shrink_bank h (by omega),fun i hi => beyond_safe (h i hi) (by omega),
    fun i hi => beyond_safe (beyond_safe (h i hi) (d:=bits (m+1)+a) (by omega)) le_rfl⟩

def restoreInput (σ : Equiv.Perm (Fin m)) (y : Fin m → Word w) :
    RoutingRecord.Data (bits (m+1)) w m :=
  fun i => (⟨(σ i).val,(σ i).isLt.trans_le
    ((Nat.le_succ m).trans (Nat.le_pow_clog (by decide) _))⟩,y i)

theorem sorted_inverse {y : Fin m → Word w} {τ : Equiv.Perm (Fin m)}
    (h : ∀ i j, i≤j → (restoreInput σ y (τ i)).1 ≤ (restoreInput σ y (τ j)).1) (i : Fin m) :
    τ i = σ.symm i := by
  have hp : Monotone (σ ∘ τ) := fun _ _ hij => h _ _ hij
  have he := Tuple.unique_monotone (f:=fun j : Fin m => j)
    (σ:=τ.trans σ) (τ:=Equiv.refl (Fin m)) hp (fun _ _ hh => hh)
  exact σ.injective ((show σ (τ i)=i from congrFun he i).trans (σ.apply_symm_apply i).symm)

theorem restore_action (hs : StableValues v x σ A) (hσ : SortedBy x σ)
    {y : ℕ → Word w} (hy : ∀ i : Fin m, Encodes v w (B i.val) (y i.val).val)
    (h : Runs n (stableCost m (bits (m+1)) w)
      (stableRows n m (bits (m+1)) w (placeBank b A) B) v) :
    WordBank v (stableBank n m (bits (m+1)) w (placeBank b A) B)
      (RestoreRouting.restore x y) := by
  have hi : RecordInputs v (restoreInput σ (fun i => y i.val)) (placeBank b A) B :=
    fun i => ⟨(hs i).2.1,hy i⟩
  obtain ⟨τ,_,ht,ho,_⟩ := stable_output hi h
  intro i
  obtain ⟨j,rfl⟩ := σ.surjective i
  rw [RestoreRouting.restore_perm x y σ hσ]
  have he : τ (σ j) = j := (sorted_inverse ho _).trans (σ.symm_apply_apply j)
  have hh := (ht (σ j)).1
  rw [he] at hh
  exact hh

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Rank Bank
section

/-! # Prefix scan of strict increases on a sorted array of arbitrary-width letters -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

def tallySpan (a w : ℕ) := 1+7*a + (incrementCost w+4*w)
def tallyBase (n a w i : ℕ) := n+2+tallySpan a w*i
def tallyNext (n a w i : ℕ) := tallyBase n a w i+(1+7*a)
def tallyMove (n a w i : ℕ) := tallyNext n a w i+incrementCost w
def tallyBank (n a w i : ℕ) :=
  if i=0 then fixedWord n 0 else moved (tallyMove n a w (i-1))
def tallyBody (n a w : ℕ) (A : DataBank) (i : ℕ) :=
  concatAt (1+7*a) (compareRows (tallyBase n a w i) (A i) (A (i+1)))
    (concatAt (incrementCost w) (incrementRows (tallyNext n a w i) (tallyBank n a w i))
       (moveRows (tallyMove n a w i) (tallyBase n a w i+7*a)
         (incrementAddr (tallyNext n a w i)) (tallyBank n a w i)))
def tallyCost (m a w : ℕ) := 2+tallySpan a w*(m-1)
def tallyRows (n a w : ℕ) (A : DataBank) :=
  concatAt 2 firstPair (tile (tallySpan a w) (tallyBody n a w A))

theorem tally_step (n a w i : ℕ) : tallyBase n a w (i+1) = tallyMove n a w i + 4*w := by
  simp only [tallyBase,tallyMove,tallyNext,tallySpan,Nat.mul_succ,Nat.add_assoc]

theorem tally_available (n a w i : ℕ) : Accepts (tallyBase n a w i) w (tallyBank n a w i) := by
  cases i with
  | zero => simpa only [tallyBase,tallyBank,if_true,Nat.mul_zero,Nat.add_zero] using
      fixedWord_safe n 0 w
  | succ i =>
    rw [tally_step,tallyBank,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
    exact moved_before _ _

theorem tally_before (n m a w : ℕ) :
    Available (n+tallyCost m a w) m w (tallyBank n a w) := by
  intro i hi
  apply (tally_available n a w i).weaken
  rw [tallyCost,← Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem tally_safe (h : Available n m a A) (w : ℕ) :
    Live n (tallyCost m a w) (tallyRows n a w A) := by
  apply concat_safe (firstPair_safe n)
  apply tile_safe
  intro i hi
  have ht : n ≤ tallyBase n a w i := (Nat.le_add_right n 2).trans (Nat.le_add_right ..)
  have hb := tally_available n a w i
  apply concat_safe (compare_safe ((h i (by omega)).weaken ht) ((h (i+1) (by omega)).weaken ht))
  apply concat_safe (increment_safe (hb.weaken (Nat.le_add_right ..)))
  exact move_safe (increment_before _ _) (hb.weaken ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
    (by omega)

theorem tally_result {r : Fin m → Word w} {y : Fin m → Word a}
    (hs : WordBank v A y)
    (h₀ : ∀ i : Fin m, i.val=0 → (r i).val=0)
    (hr : ∀ i j : Fin m, i.val+1=j.val →
      (r j).val=(r i).val+if y i<y j then 1 else 0)
    (h : Runs n (tallyCost m a w) (tallyRows n a w A) v) :
    WordBank v (tallyBank n a w) r := by
  rintro ⟨i,hi⟩
  induction i with
  | zero =>
    rw [h₀ _ rfl,tallyBank,if_pos rfl]
    exact fixedWord_run (firstPair_run (concat_run h).1) _ _
  | succ i ih =>
    let j : Fin m := ⟨i,by omega⟩
    let k : Fin m := ⟨i+1,hi⟩
    have hp := ih j.isLt
    have hb := tile_run (concat_run h).2 i (by omega)
    obtain ⟨hc,hu⟩ := concat_run hb
    obtain ⟨he,hv⟩ := concat_run hu
    have hl := compare_result hc (hs j) (hs k) (y j).isLt (y k).isLt
    have ht := move_result hv (increment_action (r:=r j) hp he) hp
    change v (tallyBase n a w i+7*a)=decide ((y j).val<(y k).val) at hl
    change Encodes v w (moved (tallyMove n a w i))
      (if v (tallyBase n a w i+7*a) then (SmallValid.incr (r j)).val else (r j).val) at ht
    rw [hl] at ht
    change Encodes v w (tallyBank n a w (i+1)) (r k).val
    rw [tallyBank,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
    have hm := hr j k rfl
    by_cases hk : y j < y k
    · rw [if_pos hk] at hm
      have hl' : (y j).val < (y k).val := hk
      rw [if_pos (decide_eq_true hl')] at ht
      have hf : (SmallValid.incr (r j)).val = (r k).val := by
        change ((r j).val+1)%2^w=(r k).val
        rw [← hm,Nat.mod_eq_of_lt (r k).isLt]
      exact hf ▸ ht
    · rw [if_neg hk,Nat.add_zero] at hm
      change ¬(y j).val < (y k).val at hk
      rw [if_neg (fun h => hk (of_decide_eq_true h))] at ht
      exact hm.symm ▸ ht

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Rank Bank TM
section

/-! # Binary printing all strict increase counters and their original-order slots -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

theorem tallySpan_fast (he : Fast e) (hd : Fast d) :
    Fast (fun q => tallySpan (e q) (d q)) :=
  nplus (nplus (fast_const 1) (nprod (fast_const 7) he))
    (nplus (incrementCost_fast hd) (nprod (fast_const 4) hd))

theorem tallyBase_fast (hl : Fast l) (he : Fast e) (hd : Fast d) (hf : Fast f) :
    Fast (fun q => tallyBase (l q) (e q) (d q) (f q)) :=
  nplus (nplus hl (fast_const 2)) (nprod (tallySpan_fast he hd) hf)

theorem tallyNext_fast (hl : Fast l) (he : Fast e) (hd : Fast d) (hf : Fast f) :
    Fast (fun q => tallyNext (l q) (e q) (d q) (f q)) :=
  nplus (tallyBase_fast hl he hd hf) (nplus (fast_const 1) (nprod (fast_const 7) he))

theorem tallyMove_fast (hl : Fast l) (he : Fast e) (hd : Fast d) (hf : Fast f) :
    Fast (fun q => tallyMove (l q) (e q) (d q) (f q)) :=
  nplus (tallyNext_fast hl he hd hf) (incrementCost_fast hd)

theorem tallyBank_fast (hl : Fast l) (he : Fast e) (hd : Fast d) :
    BinaryBank (fun q => tallyBank (l q) (e q) (d q)) := by
  intro i hi j hj
  simp only [tallyBank,ite_apply]
  exact fast_if_eq (z:=0) hi (fixedWord_fast hl (fast_const 0) hj)
    (moved_fast (tallyMove_fast hl he hd (nat_sub.comp (hi.pair (fast_const 1)))) hj)

theorem tallyBody_fast (hl : Fast l) (he : Fast e) (hd : Fast d) (hS : BinaryBank S)
    (hf : Fast f) :
    TableRows (fun q => tallyBody (l q) (e q) (d q) (S q) (f q)) := by
  intro j hj
  apply concat_fast (nplus (fast_const 1) (nprod (fast_const 7) he))
    (compare_fast (tallyBase_fast hl he hd hf) (hS hf) (hS (succ_fast.comp hf))) _ hj
  intro i hi
  exact concat_fast (incrementCost_fast hd)
    (incrementRows_fast (tallyNext_fast hl he hd hf) (tallyBank_fast hl he hd hf))
    (move_fast (tallyMove_fast hl he hd hf)
      (nplus (tallyBase_fast hl he hd hf) (nprod (fast_const 7) he))
      (incrementAddr_fast (tallyNext_fast hl he hd hf)) (tallyBank_fast hl he hd hf)) hi

theorem tallyRows_fast (hl : Fast l) (he : Fast e) (hd : Fast d) (hS : BinaryBank S) :
    TableRows (fun q => tallyRows (l q) (e q) (d q) (S q)) := by
  intro j hj
  apply concat_fast (fast_const 2) firstPair_fast _ hj
  intro i hi
  apply tile_fast (tallySpan_fast he hd) hi
  exact fun {_ _} ht hu => tallyBody_fast hl he hd hS ht hu

theorem tallyCost_fast (hf : Fast f) (he : Fast e) (hd : Fast d) :
    Fast (fun q => tallyCost (f q) (e q) (d q)) :=
  nplus (fast_const 2) (nprod (tallySpan_fast he hd) (nat_sub.comp (hf.pair (fast_const 1))))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Letter Ranks
section

/-! # A generated rank network on all input letters with original-order output -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

def innerRankSize (m a : ℕ) := stableCost m a 0 + tallyCost m a (bits (m+1))
def letterRankSize (m a : ℕ) := innerRankSize m a + stableCost m (bits (m+1)) (bits (m+1))
def rankSortBank (n m a : ℕ) (X : DataBank) := stableBank n m a 0 X X
def letterRankRows (n m a : ℕ) (X : DataBank) :=
  let w := bits (m+1)
  let M := rankSortBank n m a X
  concatAt (innerRankSize m a)
    (concatAt (stableCost m a 0) (stableRows n m a 0 X X)
      (tallyRows (n+stableCost m a 0) a w (keyBank 0 m M)))
    (stableRows (n+innerRankSize m a) m w w (placeBank 0 M)
      (tallyBank (n+stableCost m a 0) a w))
def letterRankBank (n m a : ℕ) (X : DataBank) :=
  let w := bits (m+1)
  stableBank (n+innerRankSize m a) m w w (placeBank 0 (rankSortBank n m a X))
    (tallyBank (n+stableCost m a 0) a w)

theorem letterRank_init (hx : Available n m a X) : ReadyRows n a 0 m X X :=
  ⟨hx,shrink_bank hx (Nat.zero_le _)⟩

theorem letterRank_mid (hx : Available n m a X) :
    ReadyRows (n+innerRankSize m a) (bits (m+1)) (bits (m+1)) m
      (placeBank 0 (rankSortBank n m a X))
      (tallyBank (n+stableCost m a 0) a (bits (m+1))) := by
  rw [innerRankSize,← Nat.add_assoc]
  exact ⟨lift_bank (stable_ranges (stable_before (letterRank_init hx))).2.1 (Nat.le_add_right ..),
    tally_before _ _ _ _⟩

theorem letterRank_safe (hx : Available n m a X) :
    Live n (letterRankSize m a) (letterRankRows n m a X) :=
  concat_safe (concat_safe (stable_safe (letterRank_init hx))
    (tally_safe (stable_ranges (stable_before (letterRank_init hx))).2.2 _))
    (stable_safe (letterRank_mid hx))

theorem letterRank_before (hx : Available n m a X) :
    Available (n+letterRankSize m a) m (bits (m+1)) (letterRankBank n m a X) := by
  rw [letterRankSize,← Nat.add_assoc]
  exact (stable_ranges (stable_before (letterRank_mid hx))).1

theorem restore_index {r : Fin m → Word w} (hs : StableValues v x σ A)
    (hy : ∀ i : Fin m, Encodes v w (B i.val) (r (σ i)).val)
    (h : Runs n (stableCost m (bits (m+1)) w)
      (stableRows n m (bits (m+1)) w (placeBank b A) B) v) :
    WordBank v (stableBank n m (bits (m+1)) w (placeBank b A) B) r := by
  have hi : RecordInputs v (restoreInput σ (r ∘ σ)) (placeBank b A) B :=
    fun i => ⟨(hs i).2.1,hy i⟩
  obtain ⟨τ,_,ht,ho,_⟩ := stable_output hi h
  intro i
  have hh := (ht i).1
  simp only [restoreInput,Function.comp_apply,sorted_inverse ho i,Equiv.apply_symm_apply] at hh
  exact hh

theorem letterRank_action {D : ℕ} {y : Tableaux.Word m D}
    (hx : ∀ i : Fin m, Encodes v (bits D) (X i.val) (y i).val)
    (h : Runs n (letterRankSize m (bits D)) (letterRankRows n m (bits D) X) v) :
    WordBank v (letterRankBank n m (bits D) X) (LabelRank.rank y) := by
  have hp : RecordInputs v (LabelRank.data y) X X := fun i => ⟨hx i,fun j hj => by omega⟩
  obtain ⟨h₁,h₂⟩ := concat_run h
  obtain ⟨h₃,h₄⟩ := concat_run h₁
  obtain ⟨τ,_,ht,ho,_⟩ := stable_output hp h₃
  have hu : ∀ i j, i ≤ j → y (τ i) ≤ y (τ j) := ho
  have hw : WordBank v (keyBank 0 m (rankSortBank n m (bits D) X))
      (fun i => LabelRank.letter (y (τ i))) := fun i => (ht i).2.2
  have hr := tally_result (r:=fun i => LabelRank.rank y (τ i)) hw
    (LabelRank.rank_first y τ hu) (LabelRank.rank_next y τ hu) h₄
  exact restore_index ht hr h₂

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Letter Ranks TM
section

/-! # Output-sensitive generation of both large alphabet sorts and the rank scan -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

theorem innerRankSize_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => innerRankSize (f q) (e q)) :=
  nplus (stableCost_fast hf he (fast_const 0)) (tallyCost_fast hf he (bits_small.binary.comp hf))

theorem letterRankSize_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => letterRankSize (f q) (e q)) :=
  nplus (innerRankSize_fast hf he) (stableCost_fast hf (bits_small.binary.comp hf)
    (bits_small.binary.comp hf))

theorem rankSortBank_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hS : BinaryBank S) :
    BinaryBank (fun q => rankSortBank (l q) (f q) (e q) (S q)) :=
  fun {_} hi => stableBank_fast hl hf he (fast_const 0) hS hS hi

theorem letterRankBank_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hS : BinaryBank S) :
    BinaryBank (fun q => letterRankBank (l q) (f q) (e q) (S q)) := by
  intro i hi j hj
  have hw := bits_small.binary.comp hf
  have hh : BinaryBank (fun q => placeBank 0 (rankSortBank (l q) (f q) (e q) (S q))) :=
    placeBank_fast (fast_const 0) (rankSortBank_fast hl hf he hS)
  exact stableBank_fast (nplus hl (innerRankSize_fast hf he)) hf hw hw hh
    (tallyBank_fast (nplus hl (stableCost_fast hf he (fast_const 0))) he hw) hi hj

theorem letterRankRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hS : BinaryBank S) :
    TableRows (fun q => letterRankRows (l q) (f q) (e q) (S q)) := by
  intro i hi
  have hw := bits_small.binary.comp hf
  have ht : BinaryBank (fun q => rankSortBank (l q) (f q) (e q) (S q)) :=
    rankSortBank_fast hl hf he hS
  have h₀ := stableCost_fast hf he (fast_const 0)
  have hh : BinaryBank (fun q => placeBank 0 (rankSortBank (l q) (f q) (e q) (S q))) :=
    placeBank_fast (fast_const 0) ht
  have ha : BinaryBank (fun q => tallyBank (l q + stableCost (f q) (e q) 0) (e q) (bits (f q+1))) :=
    tallyBank_fast (nplus hl h₀) he hw
  have hb : TableRows (fun q => tallyRows (l q + stableCost (f q) (e q) 0) (e q) (bits (f q+1))
      (keyBank 0 (f q) (rankSortBank (l q) (f q) (e q) (S q)))) :=
    tallyRows_fast (nplus hl h₀) he hw (keyBank_fast (fast_const 0) hf ht)
  apply concat_fast (innerRankSize_fast hf he) _
    (stableRows_fast (nplus hl (innerRankSize_fast hf he)) hf hw hw hh ha) hi
  exact fun {_} hj => concat_fast h₀ (stableRows_fast hl hf he (fast_const 0) hS hS) hb hj

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Join
section

/-! # A generated sorted join with different address and data widths for the GT arrays -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

def ledgerPayload (n m : ℕ) (Y : DataBank) := mixBanks m Y (fun _ => fixedWord n 0)
def ledgerJoinSize (m k a b : ℕ) := 2 + answerCost (m+k) a b
def ledgerJoinRows (n m k a b : ℕ) (X Y A : DataBank) :=
  concatAt 2 firstPair
    (answerRows (n+2) (m+k) a b (mixKeys n m X A) (ledgerPayload n m Y))
def ledgerJoinFlag (n m k a b i : ℕ) := answerAddr (n+2) (m+k) a b (m+i)
def ledgerJoinBank (n m k a b : ℕ) (X Y A : DataBank) (i : ℕ) :=
  historyBank (n+2) (m+k) a b (mixKeys n m X A) (ledgerPayload n m Y) (m+i)

theorem ledgerJoin_ready (hp : ReadyRows n a b m X Y) (hq : Available n k a A) :
    ReadyRows (n+2) (a+1) b (m+k) (mixKeys n m X A) (ledgerPayload n m Y) := by
  constructor
  · intro i hi
    rw [Nat.add_comm a 1]
    exact join_safe (fixedWord_safe _ _ _)
      ((mixBanks_ready hp.1 hq i hi).weaken (Nat.le_add_right _ _))
  · exact mixBanks_ready (lift_bank hp.2 (Nat.le_add_right ..))
      (fun _ _ => fixedWord_safe _ _ _)

theorem ledgerJoin_read (hp : RecordInputs v p X Y) (hq : WordBank v A q)
    (hz : FixedPair v n) :
    RecordInputs v (LabelConversion.tagged p q) (mixKeys n m X A) (ledgerPayload n m Y) := by
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [LabelConversion.tagged,Fin.append_left,mixKeys,ledgerPayload,mixBanks,
      Fin.val_castAdd,if_pos i.isLt]
    exact ⟨pack_value false hz (hp i).1,(hp i).2⟩
  | right i =>
    simp only [LabelConversion.tagged,Fin.append_right,mixKeys,ledgerPayload,mixBanks,
      Fin.val_natAdd,if_neg (Nat.not_lt.mpr (Nat.le_add_right m i.val)),Nat.add_sub_cancel_left]
    exact ⟨pack_value true hz (hq i),fixedWord_run hz _ _⟩

theorem ledgerJoin_safe (hp : ReadyRows n a b m X Y) (hq : Available n k a A) :
    Live n (ledgerJoinSize m k a b) (ledgerJoinRows n m k a b X Y A) :=
  concat_safe (firstPair_safe _) (answer_safe (ledgerJoin_ready hp hq))

theorem ledgerJoin_before (hp : ReadyRows n a b m X Y) (hq : Available n k a A) :
    Accepts (n+ledgerJoinSize m k a b) k (ledgerJoinFlag n m k a b) ∧
    Available (n+ledgerJoinSize m k a b) k b (ledgerJoinBank n m k a b X Y A) := by
  obtain ⟨h₁,h₂⟩ := answer_before (ledgerJoin_ready hp hq)
  rw [ledgerJoinSize,← Nat.add_assoc]
  exact ⟨fun i hi => h₁ (m+i) (by omega),fun i hi => h₂ (m+i) (by omega)⟩

theorem ledgerJoin_action (hp : RecordInputs v p X Y) (hq : WordBank v A q)
    (h : Runs n (ledgerJoinSize m k a b) (ledgerJoinRows n m k a b X Y A) v) :
    WordBank v (ledgerJoinBank n m k a b X Y A) (LabelConversion.lookup p q) ∧
    ∀ i : Fin k, v (ledgerJoinFlag n m k a b i.val) =
      (LabelRankJoin.lookup (p,q) i).1 := by
  obtain ⟨hf,hg⟩ := concat_run h
  have hm := answer_action (ledgerJoin_read hp hq (firstPair_run hf)) hg
  exact ⟨fun i => (hm (Fin.natAdd m i)).2,fun i => (hm (Fin.natAdd m i)).1⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Mask
section

/-! # Exact-match payloads including invalid zero rows of the occupied-letter ledger -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

def keepBank (n b i : ℕ) := moved (n+4*b*i)
def keepRows (n z b : ℕ) (F : ℕ → ℕ) (A : DataBank) :=
  tile (4*b) (fun i => moveRows (n+4*b*i) (F i) (A i) (fixedWord z 0))

theorem keep_safe {F : ℕ → ℕ} (hz : z+2 ≤ n) (hf : Accepts n k F) (ha : Available n k b A) :
    Live n (4*b*k) (keepRows n z b F A) := by
  apply tile_safe
  intro i hi
  exact move_safe ((ha i hi).weaken (Nat.le_add_right ..))
    ((fixedWord_safe _ _ _).weaken (hz.trans (Nat.le_add_right ..)))
    ((hf i hi).trans_le (Nat.le_add_right ..))

theorem keep_before (n b k : ℕ) :
    Available (n+4*b*k) k b (keepBank n b) := by
  intro i hi
  refine (moved_before (n+4*b*i) b).weaken ?_
  rw [Nat.add_assoc,← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _

def ledgerExactSize (m k a b : ℕ) := ledgerJoinSize m k a b + 4*b*k
def ledgerExactRows (n m k a b : ℕ) (X Y A : DataBank) :=
  concatAt (ledgerJoinSize m k a b) (ledgerJoinRows n m k a b X Y A)
    (keepRows (n+ledgerJoinSize m k a b) n b
      (ledgerJoinFlag n m k a b) (ledgerJoinBank n m k a b X Y A))
def ledgerExactBank (n m k a b : ℕ) := keepBank (n+ledgerJoinSize m k a b) b

theorem ledgerExact_safe (hp : ReadyRows n a b m X Y) (hq : Available n k a A) :
    Live n (ledgerExactSize m k a b) (ledgerExactRows n m k a b X Y A) :=
  concat_safe (ledgerJoin_safe hp hq) (keep_safe
    (Nat.add_le_add_left (Nat.le_add_right ..) _) (ledgerJoin_before hp hq).1
      (ledgerJoin_before hp hq).2)

theorem ledgerExact_before (hp : ReadyRows n a b m X Y) (hq : Available n k a A) :
    Accepts (n+ledgerExactSize m k a b) k (ledgerJoinFlag n m k a b) ∧
      Available (n+ledgerExactSize m k a b) k b (ledgerExactBank n m k a b) := by
  rw [ledgerExactSize,← Nat.add_assoc]
  exact ⟨(ledgerJoin_before hp hq).1.weaken (Nat.le_add_right ..),keep_before _ _ _⟩

theorem ledgerExact_action (hp : RecordInputs v p X Y) (hq : WordBank v A q)
    (h : Runs n (ledgerExactSize m k a b) (ledgerExactRows n m k a b X Y A) v) :
    ∀ i : Fin k, v (ledgerJoinFlag n m k a b i.val) = (LabelRankJoin.lookup (p,q) i).1 ∧
      Encodes v b (ledgerExactBank n m k a b i.val) (LabelRankJoin.lookup (p,q) i).2.val := by
  obtain ⟨ha,hb⟩ := concat_run h
  obtain ⟨h₁,h₂⟩ := ledgerJoin_action hp hq ha
  have hz := firstPair_run (concat_run ha).1
  intro i
  refine ⟨h₂ i,?_⟩
  have he := move_result (tile_run hb i.val i.isLt) (h₁ i) (fixedWord_run hz 0 b)
  rw [h₂] at he
  change Encodes v b _ (if (LabelRankJoin.lookup (p,q) i).1
    then LabelConversion.lookup p q i else (0 : Word b)).val
  split <;> rename_i hg
  · rw [if_pos hg] at he
    exact he
  · rw [if_neg hg] at he
    exact he

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Join TM
section

/-! # Binary gate access to variable-width predecessor and exact joins -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

theorem ledgerPayload_fast (hl : Fast l) (hf : Fast f) (hT : BinaryBank T) :
    BinaryBank (fun q => ledgerPayload (l q) (f q) (T q)) :=
  fun {_} hi => mixBanks_fast hf hT (hd:=fun {_} _ => fixedWord_fast hl (fast_const 0))
    (D:=fun q _ => fixedWord (l q) 0) hi

theorem ledgerJoinSize_fast (hf : Fast f) (hg : Fast g) (he : Fast e) (hd : Fast d) :
    Fast (fun q => ledgerJoinSize (f q) (g q) (e q) (d q)) :=
  nplus (fast_const 2) (answerCost_fast (nplus hf hg) he hd)

theorem ledgerJoinRows_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (he : Fast e) (hd : Fast d)
    (hS : BinaryBank S) (hT : BinaryBank T) (hR : BinaryBank R) :
    TableRows (fun q => ledgerJoinRows (l q) (f q) (g q) (e q) (d q) (S q) (T q) (R q)) :=
  fun {_} hi => concat_fast (fast_const 2) firstPair_fast
    (answerRows_fast (nplus hl (fast_const 2)) (nplus hf hg) he hd
      (mixKeys_fast hl hf hS hR) (ledgerPayload_fast hl hf hT)) hi

theorem ledgerJoinFlag_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (he : Fast e) (hd : Fast d) :
    TableBits (fun q => ledgerJoinFlag (l q) (f q) (g q) (e q) (d q)) :=
  fun {_} hi => answerAddr_fast (nplus hl (fast_const 2)) (nplus hf hg) he hd (nplus hf hi)

theorem ledgerJoinBank_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (he : Fast e) (hd : Fast d)
    (hS : BinaryBank S) (hT : BinaryBank T) (hR : BinaryBank R) :
    BinaryBank (fun q => ledgerJoinBank (l q) (f q) (g q) (e q) (d q) (S q) (T q) (R q)) :=
  fun {_} hi => historyBank_fast (nplus hl (fast_const 2)) (nplus hf hg) he hd
    (mixKeys_fast hl hf hS hR) (ledgerPayload_fast hl hf hT) (nplus hf hi)

theorem keepRows_fast {F : ℕ → ℕ → ℕ} (hl : Fast l) (hr : Fast r) (hd : Fast d)
    (hF : TableBits F) (hS : BinaryBank S) :
    TableRows (fun q => keepRows (l q) (r q) (d q) (F q) (S q)) := by
  intro j hj
  apply tile_fast (nprod (fast_const 4) hd) hj
  intro i k hi hk
  exact move_fast (nplus hl (nprod (nprod (fast_const 4) hd) hi))
    (hF hi) (hS hi) (fixedWord_fast hr (fast_const 0)) hk

theorem ledgerExactSize_fast (hf : Fast f) (hg : Fast g) (he : Fast e) (hd : Fast d) :
    Fast (fun q => ledgerExactSize (f q) (g q) (e q) (d q)) :=
  nplus (ledgerJoinSize_fast hf hg he hd) (nprod (nprod (fast_const 4) hd) hg)

theorem ledgerExactRows_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (he : Fast e) (hd : Fast d)
    (hS : BinaryBank S) (hT : BinaryBank T) (hR : BinaryBank R) :
    TableRows (fun q => ledgerExactRows (l q) (f q) (g q) (e q) (d q) (S q) (T q) (R q)) :=
  fun {_} hi => concat_fast (ledgerJoinSize_fast hf hg he hd)
    (ledgerJoinRows_fast hl hf hg he hd hS hT hR)
    (keepRows_fast (nplus hl (ledgerJoinSize_fast hf hg he hd)) hl hd
      (ledgerJoinFlag_fast hl hf hg he hd) (ledgerJoinBank_fast hl hf hg he hd hS hT hR)) hi

theorem ledgerExactBank_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (he : Fast e) (hd : Fast d) :
    BinaryBank (fun q => ledgerExactBank (l q) (f q) (g q) (e q) (d q)) :=
  fun {_} hi {_} hj => moved_fast (nplus (nplus hl (ledgerJoinSize_fast hf hg he hd))
    (nprod (nprod (fast_const 4) hd) hi)) hj

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Gather
section

/-! # Gathering a sorted occupied-letter ledger and attaching the ranks of every cell -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}
def storesLetters (v : ℕ → Bool) (X : DataBank) (y : Tableaux.Word m D) :=
  ∀ i : Fin m, Encodes v (bits D) (X i.val) (y i).val
def storesLedger (v : ℕ → Bool) (F : ℕ → ℕ) (Y : DataBank) (y : Tableaux.Word m D) :=
  ∀ i : Fin (min m D), v (F i.val) = (LabelRank.alphabet y i).1 ∧
    Encodes v (bits D) (Y i.val) (LabelRank.alphabet y i).2.val

def slotBank (n i : ℕ) := fixedWord n i
theorem slotBank_ready (n m D : ℕ) :
    Available (n+2) (min m D) (bits (m+1)) (slotBank n) :=
  fun _ _ => fixedWord_safe _ _ _

theorem slotBank_read (h : FixedPair v n) (m D : ℕ) :
    WordBank v (slotBank n) (@LabelRank.slot m D) :=
  fun i => fixedWord_run h _ _

def ledgerRank (n m D : ℕ) (X : DataBank) := letterRankBank (n+2) m (bits D) X
def ledgerPrep (m D : ℕ) := 2+letterRankSize m (bits D)
def ledgerGatherSize (m D : ℕ) :=
  ledgerPrep m D + ledgerExactSize m (min m D) (bits (m+1)) (bits D)
def ledgerGatherRows (n m D : ℕ) (X : DataBank) :=
  concatAt (ledgerPrep m D) (concatAt 2 firstPair (letterRankRows (n+2) m (bits D) X))
    (ledgerExactRows (n+ledgerPrep m D) m (min m D) (bits (m+1)) (bits D)
      (ledgerRank n m D X) X (slotBank n))
def ledgerGatherFlag (n m D : ℕ) :=
  ledgerJoinFlag (n+ledgerPrep m D) m (min m D) (bits (m+1)) (bits D)
def ledgerGatherBank (n m D : ℕ) :=
  ledgerExactBank (n+ledgerPrep m D) m (min m D) (bits (m+1)) (bits D)

theorem ledgerPrep_ready (hx : Available n m (bits D) X) :
    ReadyRows (n+ledgerPrep m D) (bits (m+1)) (bits D) m (ledgerRank n m D X) X ∧
      Available (n+ledgerPrep m D) (min m D) (bits (m+1)) (slotBank n) := by
  rw [ledgerPrep,← Nat.add_assoc]
  have h := lift_bank hx (Nat.le_add_right n 2)
  exact ⟨⟨letterRank_before h,lift_bank h (Nat.le_add_right ..)⟩,
    lift_bank (slotBank_ready n m D) (Nat.le_add_right ..)⟩

theorem ledgerGather_safe (hx : Available n m (bits D) X) :
    Live n (ledgerGatherSize m D) (ledgerGatherRows n m D X) :=
  concat_safe (concat_safe (firstPair_safe _) (letterRank_safe (lift_bank hx (Nat.le_add_right ..))))
    (ledgerExact_safe (ledgerPrep_ready hx).1 (ledgerPrep_ready hx).2)

theorem ledgerGather_before (hx : Available n m (bits D) X) :
    Available (n+ledgerGatherSize m D) m (bits (m+1)) (ledgerRank n m D X) ∧
      Accepts (n+ledgerGatherSize m D) (min m D) (ledgerGatherFlag n m D) ∧
      Available (n+ledgerGatherSize m D) (min m D) (bits D) (ledgerGatherBank n m D) := by
  rw [ledgerGatherSize,← Nat.add_assoc]
  exact ⟨lift_bank (ledgerPrep_ready hx).1.1 (Nat.le_add_right ..),
    ledgerExact_before (ledgerPrep_ready hx).1 (ledgerPrep_ready hx).2⟩

theorem ledgerGather_action (hx : storesLetters v X y)
    (h : Runs n (ledgerGatherSize m D) (ledgerGatherRows n m D X) v) :
    WordBank v (ledgerRank n m D X) (LabelRank.rank y) ∧
      storesLedger v (ledgerGatherFlag n m D) (ledgerGatherBank n m D) y := by
  obtain ⟨ha,hb⟩ := concat_run h
  obtain ⟨hc,hd⟩ := concat_run ha
  have hr := letterRank_action (y:=y) hx hd
  have hu : RecordInputs v (LabelRank.gather y).1 (ledgerRank n m D X) X :=
    fun i => ⟨hr i,hx i⟩
  refine ⟨hr,?_⟩
  intro i
  rw [← LabelRank.gather_eq]
  exact ledgerExact_action hu (slotBank_read (firstPair_run hc) m D) hb i

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Scatter
section

/-! # Reconstructing every original d-ary letter from its rank and ledger register -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

def ledgerScatterSize (m D : ℕ) := 2+ledgerExactSize (min m D) m (bits (m+1)) (bits D)
def ledgerScatterRows (n m D : ℕ) (Y X : DataBank) :=
  concatAt 2 firstPair (ledgerExactRows (n+2) (min m D) m (bits (m+1)) (bits D) (slotBank n) Y X)
def ledgerScatterBank (n m D : ℕ) :=
  ledgerExactBank (n+2) (min m D) m (bits (m+1)) (bits D)

theorem ledgerScatter_safe (hY : Available n (min m D) (bits D) Y)
    (hX : Available n m (bits (m+1)) X) :
    Live n (ledgerScatterSize m D) (ledgerScatterRows n m D Y X) :=
  concat_safe (firstPair_safe _) (ledgerExact_safe
    ⟨slotBank_ready n m D,lift_bank hY (Nat.le_add_right ..)⟩ (lift_bank hX (Nat.le_add_right ..)))

theorem ledgerScatter_before (n m D : ℕ) :
    Available (n+ledgerScatterSize m D) m (bits D) (ledgerScatterBank n m D) := by
  rw [ledgerScatterSize,← Nat.add_assoc,ledgerExactSize,← Nat.add_assoc]
  exact keep_before _ _ _

theorem ledgerScatter_action {F : ℕ → ℕ} (hY : storesLedger v F Y y)
    (hX : WordBank v X (LabelRank.rank y))
    (h : Runs n (ledgerScatterSize m D) (ledgerScatterRows n m D Y X) v) :
    storesLetters v (ledgerScatterBank n m D) y := by
  obtain ⟨ha,hb⟩ := concat_run h
  have hu : RecordInputs v (LabelRank.scatter y).1 (slotBank n) Y :=
    fun i => ⟨slotBank_read (firstPair_run ha) m D i,(hY i).2⟩
  intro i
  have ht := (ledgerExact_action hu hX hb i).2
  change Encodes v (bits D) _ (LabelRankJoin.lookup (LabelRank.scatter y) i).2.val at ht
  rw [LabelRank.scatter_eq] at ht
  exact ht

theorem slotBank_fast (hl : Fast l) : BinaryBank (fun q => slotBank (l q)) :=
  fun {_} hi {_} hj => fixedWord_fast hl hi hj

theorem ledgerScatterSize_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => ledgerScatterSize (f q) (g q)) :=
  nplus (fast_const 2) (ledgerExactSize_fast (min_binary hf hg) hf (bits_small.binary.comp hf)
    (index_fast.comp hg))

theorem ledgerScatterRows_fast (hl : Fast l) (hf : Fast f) (hg : Fast g)
    (hT : BinaryBank T) (hS : BinaryBank S) :
    TableRows (fun q => ledgerScatterRows (l q) (f q) (g q) (T q) (S q)) :=
  fun {_} hi => concat_fast (fast_const 2) firstPair_fast
    (ledgerExactRows_fast (nplus hl (fast_const 2)) (min_binary hf hg) hf
      (bits_small.binary.comp hf) (index_fast.comp hg) (slotBank_fast hl) hT hS) hi

theorem ledgerScatterBank_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => ledgerScatterBank (l q) (f q) (g q)) :=
  fun {_} hi {_} hj => ledgerExactBank_fast (nplus hl (fast_const 2)) (min_binary hf hg) hf
      (bits_small.binary.comp hf) (index_fast.comp hg) hi hj

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Gather TM
section

/-! # One machine for all ledger cells, including zero slots and both length parameters -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

theorem ledgerRank_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (hS : BinaryBank S) :
    BinaryBank (fun q => ledgerRank (l q) (f q) (g q) (S q)) :=
  fun {_} hi {_} hj => letterRankBank_fast (nplus hl (fast_const 2)) hf (index_fast.comp hg) hS hi hj

theorem ledgerPrep_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => ledgerPrep (f q) (g q)) :=
  nplus (fast_const 2) (letterRankSize_fast hf (index_fast.comp hg))

theorem ledgerGatherSize_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => ledgerGatherSize (f q) (g q)) :=
  nplus (ledgerPrep_fast hf hg) (ledgerExactSize_fast hf (min_binary hf hg)
    (bits_small.binary.comp hf) (index_fast.comp hg))

theorem ledgerGatherFlag_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => ledgerGatherFlag (l q) (f q) (g q)) :=
  fun {_} hi => ledgerJoinFlag_fast (nplus hl (ledgerPrep_fast hf hg)) hf (min_binary hf hg)
    (bits_small.binary.comp hf) (index_fast.comp hg) hi

theorem ledgerGatherBank_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => ledgerGatherBank (l q) (f q) (g q)) :=
  fun {_} hi {_} hj => ledgerExactBank_fast (nplus hl (ledgerPrep_fast hf hg)) hf (min_binary hf hg)
    (bits_small.binary.comp hf) (index_fast.comp hg) hi hj

theorem ledgerGatherRows_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (hS : BinaryBank S) :
    TableRows (fun q => ledgerGatherRows (l q) (f q) (g q) (S q)) := by
  intro i hi
  apply concat_fast (ledgerPrep_fast hf hg) _
    (ledgerExactRows_fast (nplus hl (ledgerPrep_fast hf hg)) hf (min_binary hf hg)
      (bits_small.binary.comp hf) (index_fast.comp hg) (ledgerRank_fast hl hf hg hS) hS
        (slotBank_fast hl)) hi
  exact fun {_} hj => concat_fast (fast_const 2) firstPair_fast
    (letterRankRows_fast (nplus hl (fast_const 2)) hf (index_fast.comp hg) hS) hj

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Bits
section

/-! # The physical packed alphabet includes its validity bits and uses little-endian letters -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ} {H : ℕ → ℕ → ℕ}

theorem packed_at {α : Type} [Encoding α] {P : Packed m α}
    (h : AtBits v z (code P)) (i : Fin m) :
    Reads v (wordAt z (width α) i.val) (code (P.data i)) := by
  intro j
  have hv : z+(finProdFinEquiv (i,j)).val = wordAt z (width α) i.val j.val := by
    change z+(j.val+width α*i.val) = z+width α*i.val+j.val
    omega
  rw [← hv]
  exact (h (finProdFinEquiv (i,j))).trans (SchurCode.pack_bit (fun r => code (P.data r)) i j)

theorem reads_binary {P : ℕ → ℕ} {x : Word w} :
    Reads v P (code x) ↔ Encodes v w P x.val := by
  rw [reads_word (fin_numbered x),SortedJoin.width_word]

theorem packed_words_in {L : Fin m → Word w}
    (h : AtBits v z (code (Packed.mk L))) :
    WordBank v (wordAt z w) L := by
  intro i
  have hu := reads_binary.mp (packed_at h i)
  rw [SortedJoin.width_word] at hu
  exact hu

theorem packed_words_out {L : Fin m → Word w}
    (h : WordBank v X L) :
    Reads v (interleave w X) (code (Packed.mk L)) := by
  have ht := reads_packed (x:=Packed.mk L) (Z:=X) (v:=v)
    (fun i => reads_binary.mpr (h i))
  rw [SortedJoin.width_word] at ht
  exact ht

def flagPort (F : ℕ → ℕ) (X : DataBank) (i : ℕ) := joinAt 1 (fun _ => F i) (X i)
def ledgerPort (D : ℕ) (F : ℕ → ℕ) (X : DataBank) :=
  interleave (1+bits D) (flagPort F X)

def ledgerPayloadAt (z D : ℕ) := placeBank 1 (wordAt z (1+bits D))
def ledgerFlagAt (z D i : ℕ) := wordAt z (1+bits D) i 0

theorem ledgerPort_safe (hf : Accepts n (min m D) F) (hx : Available n (min m D) (bits D) X) :
    Accepts n (width (Ledger m D)) (ledgerPort D F X) := by
  rw [ledgerWidth]
  exact interleave_safe (fun i hi => join_safe (fun _ _ => hf i hi) (hx i hi))

theorem ledgerPayload_before (z m D : ℕ) :
    Available (z+width (Ledger m D)) (min m D) (bits D) (ledgerPayloadAt z D) := by
  rw [ledgerWidth]
  exact fun i hi => (split_safe (wordAt_before z (min m D) (1+bits D) i hi)).2

theorem ledger_read (h : AtBits v z (ledgerBits (LabelRank.alphabet y))) :
    storesLedger v (ledgerFlagAt z D) (ledgerPayloadAt z D) y := by
  intro i
  let t := LabelRank.alphabet y i
  have hi := packed_at (P:=Packed.mk (LabelRank.alphabet y)) h i
  have h₀ := reads_word (pair_numbered (bool_numbered t.1) (fin_numbered t.2)
    (by cases t.1 <;> decide)) |>.mp hi
  have hh : width (AlphabetEntry D) = 1+bits D := by
    rw [BitCircuit.width_product,SortedJoin.width_word]; rfl
  rw [hh] at h₀
  have hf := split_value (w:=1) (d:=bits D) (x:=t.2.val) (y:=t.1.toNat)
    (by cases t.1 <;> decide) h₀
  have hb := hf.1 0 (by decide)
  have hc : t.1.toNat.testBit 0 = t.1 := by cases t.1 <;> rfl
  exact ⟨hb.trans hc,hf.2⟩

theorem ledger_write (h : storesLedger v F X y) :
    Reads v (ledgerPort D F X) (ledgerBits (LabelRank.alphabet y)) := by
  have ha : width (AlphabetEntry D) = 1+bits D := by
    rw [BitCircuit.width_product,SortedJoin.width_word]; rfl
  unfold ledgerPort
  rw [← ha]
  apply reads_packed
  intro i
  exact Reads.paired (fun _ => (h i).1) (reads_binary.mpr (h i).2)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Codec
section

/-! # Compiling any pair of binary-addressed Boolean maps into a clean reversible conversion -/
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

open NandCompiler (ket join)

structure BinaryMap (n m : ℕ) where
  count : ℕ
  rows : ℕ → Step
  out : ℕ → ℕ
  pos : 0<m
  safe : Live n count rows
  ready : Accepts (n+count) m out

def ComputesBits (F : BinaryMap n m) (x : Bits n) (y : Bits m) :=
  ∀ v, AtBits v 0 x → Runs n F.count F.rows v → Reads v F.out y

def bridgeRoom (F : BinaryMap n m) (G : BinaryMap m n) := n + m + F.count + G.count + 3

theorem bridgeSpan (F : BinaryMap n m) (G : BinaryMap m n) :
    n+m ≤ bridgeRoom F G := by unfold bridgeRoom;omega

theorem bridgeSlot (F : BinaryMap n m) (h : n+m+F.count+3 ≤ N) :
    Windows N 0 n n m (n+m) F.count :=
  ⟨F.pos,Or.inl (by omega),by omega,le_rfl,by omega,by omega⟩

theorem bridgeFirst (F : BinaryMap n m) (G : BinaryMap m n) :
    n+m+F.count+3 ≤ bridgeRoom F G := by unfold bridgeRoom;omega

theorem bridgeSecond (F : BinaryMap n m) (G : BinaryMap m n) :
    m+n+G.count+3 ≤ bridgeRoom F G := by unfold bridgeRoom;omega

def mapEmit (F : BinaryMap n m) (h : n+m+F.count+3 ≤ N) :=
  windowEmit (bridgeSlot F h) F.safe F.ready

def codec (F : BinaryMap n m) (G : BinaryMap m n) : Circuit (bridgeRoom F G) :=
  frontBridge (bridgeSpan F G) (mapEmit F (bridgeFirst F G)) (mapEmit G (bridgeSecond F G))

theorem codec_fee (F : BinaryMap n m) (G : BinaryMap m n) :
    (codec F G).length ≤ 12*(F.count+G.count) + n + 2*m := by
  rw [codec,bridge_length _ G.pos]
  have h₁ : (mapEmit F (bridgeFirst F G)).length ≤ 12*F.count+m :=
    (window_cost (bridgeSlot F (bridgeFirst F G)) F.safe F.ready).2
  have h₂ : (mapEmit G (bridgeSecond F G)).length ≤ 12*G.count+n :=
    (window_cost (bridgeSlot G (bridgeSecond F G)) G.safe G.ready).2
  omega

theorem codec_run {F : BinaryMap n m} {G : BinaryMap m n} {x : Bits n} {y : Bits m}
    (hf : ComputesBits F x y) (hg : ComputesBits G y x) :
    run (codec F G) (ReachPad ((Nat.le_add_right ..).trans (bridgeSpan F G)) (ket x)) =
      ReachPad ((Nat.le_add_left ..).trans (bridgeSpan F G)) (ket y) :=
  clean_bridge (bridgeSpan F G) G.pos ((Nat.le_add_right ..).trans (bridgeSpan F G))
    ((Nat.le_add_left ..).trans (bridgeSpan F G))
    ((Nat.le_add_right ..).trans (bridgeFirst F G)) ((Nat.le_add_right ..).trans (bridgeSecond F G))
    (window_transfer (bridgeSlot F (bridgeFirst F G)) F.safe F.ready hf)
    (window_transfer (bridgeSlot G (bridgeSecond F G)) G.safe G.ready hg)

theorem codec_reverse {F : BinaryMap n m} {G : BinaryMap m n} {x : Bits n} {y : Bits m}
    (hf : ComputesBits F x y) (hg : ComputesBits G y x) :
    run (dagger (codec F G)) (ReachPad ((Nat.le_add_left ..).trans (bridgeSpan F G)) (ket y)) =
      ReachPad ((Nat.le_add_right ..).trans (bridgeSpan F G)) (ket x) :=
  undo_action (codec_run hf hg)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Codec TM
section

/-! # Uniform binary program needed by both directions of each conversion -/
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

variable {L M P : ℕ → ℕ} {F : ∀ q, BinaryMap (L q) (M q)} {G : ∀ q, BinaryMap (M q) (L q)}

structure BinaryPrinted (F : ∀ q, BinaryMap (L q) (M q)) : Prop where
  count : Fast (fun q => (F q).count)
  rows : TableRows (fun q : ℕ => (F q.unpair.1).rows)
  ports : TableBits (fun q : ℕ => (F q.unpair.1).out)

theorem bridgeRoom_fast (hl : Fast L) (hm : Fast M) (hf : BinaryPrinted F) (hg : BinaryPrinted G) :
    Fast (fun q => bridgeRoom (F q) (G q)) :=
  nplus (nplus (nplus (nplus hl hm) hf.count) hg.count) (fast_const 3)

theorem mapEmit_print (hl : Fast L) (hm : Fast M) (hp : Fast P) (hf : BinaryPrinted F)
    (h : ∀ q, L q+M q+(F q).count+3 ≤ P q) :
    Uniform parameters P (fun q => mapEmit (F q) (h q)) :=
  window_print (R:=fun q => (F q).rows) (O:=fun q => (F q).out)
    hp (fast_const 0) hl hl hm (nplus hl hm) hf.count (hf.rows TMPair.unpair.snd)
    (hf.ports (min_binary TMPair.unpair.snd
      (nat_sub.comp ((hm.comp TMPair.unpair.fst).pair (fast_const 1)))))
    (fun q => bridgeSlot (F q) (h q)) (fun q => (F q).safe) (fun q => (F q).ready)

theorem codec_print (hl : Fast L) (hm : Fast M) (hf : BinaryPrinted F) (hg : BinaryPrinted G) :
    Uniform parameters (fun q => bridgeRoom (F q) (G q)) (fun q => codec (F q) (G q)) :=
  uniform_frontBridge (bridgeRoom_fast hl hm hf hg) hl hm (fun q => bridgeSpan (F q) (G q))
    (fun q => (G q).pos)
    (mapEmit_print hl hm (bridgeRoom_fast hl hm hf hg) hf (fun q => bridgeFirst (F q) (G q)))
    (mapEmit_print hm hl (bridgeRoom_fast hl hm hf hg) hg (fun q => bridgeSecond (F q) (G q)))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Digit
section

/-! # A generated map from the packed d-ary word to the exact ranked-word packet -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ} {H : ℕ → ℕ → ℕ}

abbrev digitLength (m D : ℕ) := m * bits D
abbrev rankedLength (m D : ℕ) := width (Ledger m D)+digitLength m (min m D)

theorem digitLetters_read (h : AtBits v z (code (digitInput y))) :
    storesLetters v (wordAt z (bits D)) y :=
  fun i => (reads_word (fin_numbered (y i))).mp (packed_at h i)

theorem digitLetters_write (h : storesLetters v X y) :
    Reads v (interleave (bits D) X) (code (digitInput y)) :=
  reads_packed (x:=digitInput y) (Z:=X) fun i => (reads_word (fin_numbered (y i))).mpr (h i)

theorem bareWords_ready (m D : ℕ) :
    Available (digitLength m D) m (bits D) (wordAt 0 (bits D)) :=
  lift_bank (wordAt_before 0 m (bits D)) (by rw [Nat.zero_add])

theorem rank_narrow (m D : ℕ) : bits (min m D) ≤ bits (m+1) :=
  Nat.clog_mono_right 2 ((min_le_left m D).trans (Nat.le_succ m))

theorem rank_crop (h : WordBank v X (LabelRank.rank y)) :
    storesLetters v X (rankedWord y) :=
  fun i j hj => h i j (hj.trans_le (rank_narrow m D))

def ledgerTo (hm : 2≤m) (hd : 2≤D) : BinaryMap (digitLength m D) (rankedLength m D) where
  count := ledgerGatherSize m D
  rows := ledgerGatherRows (digitLength m D) m D (wordAt 0 (bits D))
  out := joinAt (width (Ledger m D))
    (ledgerPort D (ledgerGatherFlag (digitLength m D) m D) (ledgerGatherBank (digitLength m D) m D))
    (interleave (bits (min m D)) (ledgerRank (digitLength m D) m D (wordAt 0 (bits D))))
  pos := Nat.add_pos_right _ (Nat.mul_pos (by omega) (Nat.clog_pos (by decide) (by omega)))
  safe := ledgerGather_safe (bareWords_ready m D)
  ready := by
    have ht := ledgerGather_before (bareWords_ready m D)
    exact join_safe (ledgerPort_safe ht.2.1 ht.2.2)
      (interleave_safe (shrink_bank ht.1 (rank_narrow m D)))

theorem ledgerTo_action (hm : 2≤m) (hd : 2≤D) (y : Tableaux.Word m D) :
    ComputesBits (ledgerTo hm hd) (code (digitInput y)) (code (digitCompressed y)) := by
  intro v hv hs
  have ht := ledgerGather_action (n:=digitLength m D) (digitLetters_read hv) hs
  exact (ledger_write ht.2).paired (digitLetters_write (rank_crop ht.1))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Original
section

/-! # Unpacking a ranked packet with exact high-bit padding for the inverse lookup -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ} {H : ℕ → ℕ → ℕ}

def highBank (z w : ℕ) (X : DataBank) (i : ℕ) := zeroHigh z w (X i)
theorem highBank_safe (hz : z<n) (hx : Available n m w X) (b : ℕ) :
    Available n m b (highBank z w X) :=
  fun i hi => zeroHigh_safe hz (hx i hi) b

theorem zeroPad_read {P : ℕ → ℕ} (hz : FixedPair v z) (hx : Encodes v w P i) (hi : i<2^w)
    (b : ℕ) : Encodes v b (zeroHigh z w P) i := by
  intro j hj
  unfold zeroHigh
  split
  · exact hx _ ‹_›
  · rw [hz.1,Nat.testBit_lt_two_pow (hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

def rankBus (m D : ℕ) := highBank (rankedLength m D) (bits (min m D))
  (wordAt (0+width (Ledger m D)) (bits (min m D)))

theorem rankBus_ready (m D : ℕ) :
    Available (rankedLength m D+2) m (bits (m+1)) (rankBus m D) :=
  highBank_safe (Nat.lt_add_of_pos_right (by decide))
    (lift_bank (wordAt_before (0+width (Ledger m D)) m (bits (min m D)))
      (by unfold rankedLength digitLength; omega)) _

theorem rankBus_read (hz : FixedPair v (rankedLength m D))
    (h : AtBits v (0+width (Ledger m D)) (code (digitInput (rankedWord y)))) :
    WordBank v (rankBus m D) (LabelRank.rank y) :=
  fun i => zeroPad_read hz (digitLetters_read h i)
    ((rankedWord y i).isLt.trans_le (Nat.le_pow_clog (by decide) _)) _

def ledgerFrom (hm : 2≤m) (hd : 2≤D) : BinaryMap (rankedLength m D) (digitLength m D) where
  count := 2+ledgerScatterSize m D
  rows := concatAt 2 firstPair (ledgerScatterRows (rankedLength m D+2) m D
    (ledgerPayloadAt 0 D) (rankBus m D))
  out := interleave (bits D) (ledgerScatterBank (rankedLength m D+2) m D)
  pos := Nat.mul_pos (by omega) (Nat.clog_pos (by decide) hd)
  safe := concat_safe (firstPair_safe _)
    (ledgerScatter_safe (lift_bank (ledgerPayload_before 0 m D)
      (by unfold rankedLength; omega)) (rankBus_ready m D))
  ready := by
    rw [← Nat.add_assoc]
    exact interleave_safe (ledgerScatter_before _ _ _)

theorem ledgerFrom_action (hm : 2≤m) (hd : 2≤D) (y : Tableaux.Word m D) :
    ComputesBits (ledgerFrom hm hd) (code (digitCompressed y)) (code (digitInput y)) := by
  intro v hv hs
  obtain ⟨ha,hb⟩ := at_pair.mp hv
  unfold ledgerFrom at hs
  dsimp only at hs
  obtain ⟨hc,he⟩ := concat_run hs
  exact digitLetters_write (ledgerScatter_action (n:=rankedLength m D+2) (y:=y)
    (ledger_read (y:=y) ha) (rankBus_read (firstPair_run hc) hb) he)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Ports TM
section

/-! # Binary descriptions of every ledger port in physical register order -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ} {H : ℕ → ℕ → ℕ}

theorem highBank_fast (hl : Fast l) (hd : Fast d) (hS : BinaryBank S) :
    BinaryBank (fun q => highBank (l q) (d q) (S q)) :=
  fun {_} hi {_} hj => zeroHigh_fast hl hd (hS hi) hj

theorem ledgerWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => width (Ledger (f q) (g q))) := by
  simp only [ledgerWidth]
  exact nprod (min_binary hf hg) (nplus (fast_const 1) (index_fast.comp hg))

theorem digitLength_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => digitLength (f q) (g q)) := nprod hf (index_fast.comp hg)

theorem rankedLength_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => rankedLength (f q) (g q)) :=
  nplus (ledgerWidth_fast hf hg) (digitLength_fast hf (min_binary hf hg))

theorem rankBus_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => rankBus (f q) (g q)) :=
  fun {_} hi {_} hj => highBank_fast (rankedLength_fast hf hg)
    (index_fast.comp (min_binary hf hg))
    (wordAt_fast (nplus (fast_const 0) (ledgerWidth_fast hf hg))
      (index_fast.comp (min_binary hf hg))) hi hj

theorem ledgerPayloadAt_fast (hl : Fast l) (hg : Fast g) :
    BinaryBank (fun q => ledgerPayloadAt (l q) (g q)) :=
  fun {_} hi {_} hj => placeBank_fast (fast_const 1)
    (wordAt_fast hl (nplus (fast_const 1) (index_fast.comp hg))) hi hj

theorem flagPort_fast (hF : TableBits H) (hS : BinaryBank S) :
    BinaryBank (fun q => flagPort (H q) (S q)) :=
  fun {i} hi {_} hj => joinAt_fast (fast_const 1)
    (A:=fun q _ => H q (i q)) (fun {_} _ => hF hi) (hS hi) hj

theorem ledgerPort_fast (hg : Fast g) (hF : TableBits H) (hS : BinaryBank S) :
    TableBits (fun q => ledgerPort (g q) (H q) (S q)) :=
  fun {_} hi => interleave_fast (nplus (fast_const 1) (index_fast.comp hg))
    (flagPort_fast hF hS) hi

theorem digitTo_fast (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => joinAt (width (Ledger (f q) (g q)))
      (ledgerPort (g q) (ledgerGatherFlag (digitLength (f q) (g q)) (f q) (g q))
        (ledgerGatherBank (digitLength (f q) (g q)) (f q) (g q)))
      (interleave (bits (min (f q) (g q))) (ledgerRank (digitLength (f q) (g q)) (f q) (g q)
        (wordAt 0 (bits (g q)))))) :=
  fun {_} hi => joinAt_fast (ledgerWidth_fast hf hg)
    (ledgerPort_fast hg (ledgerGatherFlag_fast (digitLength_fast hf hg) hf hg)
      (ledgerGatherBank_fast (digitLength_fast hf hg) hf hg))
    (interleave_fast (index_fast.comp (min_binary hf hg))
      (ledgerRank_fast (digitLength_fast hf hg) hf hg
        (wordAt_fast (fast_const 0) (index_fast.comp hg)))) hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Machine
section

/-! # Uniform generation and exact coherent action of the rank-and-ledger conversion -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ} {H : ℕ → ℕ → ℕ}

theorem ledgerTo_print (hf : Fast f) (hg : Fast g)
    (hm : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => ledgerTo (hm q) (hd q)) := by
  have ht := hf.comp TMPair.unpair.fst
  have hu := hg.comp TMPair.unpair.fst
  refine ⟨ledgerGatherSize_fast hf hg,?_,?_⟩
  · intro i hi
    exact ledgerGatherRows_fast (digitLength_fast ht hu) ht hu
      (wordAt_fast (fast_const 0) (index_fast.comp hu)) hi
  · exact fun {_} hi => digitTo_fast ht hu hi

theorem ledgerFrom_print (hf : Fast f) (hg : Fast g)
    (hm : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => ledgerFrom (hm q) (hd q)) := by
  have ht := hf.comp TMPair.unpair.fst
  have hu := hg.comp TMPair.unpair.fst
  have hb := nplus (rankedLength_fast ht hu) (fast_const 2)
  refine ⟨nplus (fast_const 2) (ledgerScatterSize_fast hf hg),?_,?_⟩
  · intro i hi
    exact concat_fast (fast_const 2) firstPair_fast
      (ledgerScatterRows_fast hb ht hu (ledgerPayloadAt_fast (fast_const 0) hu)
        (rankBus_fast ht hu)) hi
  · intro i hi
    exact interleave_fast (index_fast.comp hu) (ledgerScatterBank_fast hb ht hu) hi

def ledgerSpace (m D : ℕ) :=
  digitLength m D + rankedLength m D + ledgerGatherSize m D + (2+ledgerScatterSize m D) + 3

def ledgerMachine (hm : 2≤m) (hd : 2≤D) : Circuit (ledgerSpace m D) :=
  codec (ledgerTo hm hd) (ledgerFrom hm hd)

theorem ledgerMachine_print (hf : Fast f) (hg : Fast g)
    (hm : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => ledgerSpace (f q) (g q)) (fun q => ledgerMachine (hm q) (hd q)) :=
  codec_print (digitLength_fast hf hg) (rankedLength_fast hf hg)
    (ledgerTo_print hf hg hm hd) (ledgerFrom_print hf hg hm hd)

theorem ledgerSpace_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => ledgerSpace (f q) (g q)) :=
  nplus (nplus (nplus (nplus (digitLength_fast hf hg) (rankedLength_fast hf hg))
    (ledgerGatherSize_fast hf hg)) (nplus (fast_const 2) (ledgerScatterSize_fast hf hg))) (fast_const 3)

theorem digitFits (m D : ℕ) : digitLength m D ≤ ledgerSpace m D := by unfold ledgerSpace;omega
theorem rankedFits (m D : ℕ) : rankedLength m D ≤ ledgerSpace m D := by unfold ledgerSpace;omega

theorem ledgerMachine_ket (hm : 2≤m) (hd : 2≤D) (y : Tableaux.Word m D) :
    run (ledgerMachine hm hd) (ReachPad (digitFits m D) (ket (code (digitInput y)))) =
      ReachPad (rankedFits m D) (ket (code (digitCompressed y))) :=
  codec_run (ledgerTo_action hm hd y) (ledgerFrom_action hm hd y)

theorem ledgerMachine_exact (hm : 2≤m) (hd : 2≤D) (α : Tableaux.Word m D → ℂ) :
    let x := ReachPad (digitFits m D) (∑ y, α y • ket (code (digitInput y)))
    let z := ReachPad (rankedFits m D) (∑ y, α y • ket (code (digitCompressed y)))
    run (ledgerMachine hm hd) x = z ∧ run (dagger (ledgerMachine hm hd)) z = x := by
  intro x z
  suffices h : run (ledgerMachine hm hd) x = z from ⟨h,undo_action h⟩
  simp only [x,z,map_sum,map_smul,ledgerMachine_ket]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Size
section

/-! # Explicit costs for an arbitrary pair of widths and a common sorting length -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ} {H : ℕ → ℕ → ℕ}

def joinMass (m a b : ℕ) := m * (a+b+bits (m+1)+1) * bits (m+1)^2

theorem scanPos (hm : 2≤m) : 1≤bits (m+1) := Nat.clog_pos (by decide) (by omega)

theorem joinMass_basic (hm : 2≤m) (a b : ℕ) :
    2 ≤ joinMass m a b ∧ m ≤ joinMass m a b ∧
      m*(a+b+bits (m+1)+1) ≤ joinMass m a b := by
  have h := scanPos hm
  have ht : m*(a+b+bits (m+1)+1) ≤ joinMass m a b :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hu := (Nat.le_mul_of_pos_right m (Nat.succ_pos _)).trans ht
  exact ⟨hm.trans hu,hu,ht⟩

theorem stableCost_bound (hm : 2≤m) (a b : ℕ) :
    stableCost m a b ≤ 25 * joinMass m a b := by
  have hu : bits m ≤ bits (m+1) := Nat.clog_mono_right 2 (Nat.le_succ m)
  have h : 1 + 11*(packedSize a b m + 1) ≤ 12*(a+b+bits (m+1)+1) := by
    unfold packedSize;omega
  have ht : sortSteps m (packedSize a b m+1) ≤ 24 * joinMass m a b := by
    refine (sort_limit hm _).trans ?_
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h)
      (Nat.pow_le_pow_left hu 2))).trans_eq (by unfold joinMass;ring)
  have hs := (joinMass_basic hm a b).1
  unfold stableCost
  omega

theorem joinMass_charge (hm : 2≤m) (a b : ℕ) :
    joinMass m (a+1) b ≤ 2 * joinMass m a b ∧
    joinMass m (bits (m+1)) (reportWidth a b) ≤ 2 * joinMass m a b := by
  unfold joinMass reportWidth
  constructor
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m
      (show a+1+b+bits (m+1)+1 ≤ 2*(a+b+bits (m+1)+1) by omega))).trans_eq (by ring)
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m
      (show bits (m+1)+(b+(a+1))+bits (m+1)+1 ≤ 2*(a+b+bits (m+1)+1) by omega))).trans_eq (by ring)

theorem answerCost_bound (hm : 2≤m) (a b : ℕ) :
    answerCost m a b ≤ 125 * joinMass m a b := by
  obtain ⟨h₁,h₂⟩ := joinMass_charge hm a b
  have ha := stableCost_bound hm (a+1) b
  have hb := stableCost_bound hm (bits (m+1)) (reportWidth a b)
  obtain ⟨hc,_,hd⟩ := joinMass_basic hm a b
  have he : 4*reportWidth a b*m + exactCost a*m ≤ 20*(m*(a+b+bits (m+1)+1)) := by
    rw [← Nat.add_mul,Nat.mul_comm _ m,Nat.mul_left_comm 20]
    exact Nat.mul_le_mul_left _ (by unfold reportWidth exactCost;omega)
  unfold answerCost historyCost recentCost scanCost archiveCost
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Charge
section

/-! # The two full tables of ranks and letter names cost linear times polylogarithmic overhead -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ} {H : ℕ → ℕ → ℕ}

theorem ledgerJoin_bound (h : 2≤m+k) (a b : ℕ) :
    ledgerJoinSize m k a b ≤ 126 * joinMass (m+k) a b := by
  unfold ledgerJoinSize
  have := answerCost_bound h a b
  have := (joinMass_basic h a b).1
  omega

theorem ledgerExact_bound (h : 2≤m+k) (a b : ℕ) :
    ledgerExactSize m k a b ≤ 130 * joinMass (m+k) a b := by
  have ht : 4*b*k ≤ 4*((m+k)*(a+b+bits (m+k+1)+1)) := by
    rw [Nat.mul_assoc,Nat.mul_comm b k]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have hs := ledgerJoin_bound h a b
  have hh := (joinMass_basic h a b).2.2
  unfold ledgerExactSize
  omega

theorem letterRank_bound (hm : 2≤m) (a : ℕ) :
    letterRankSize m a ≤ 112 * joinMass m a 0 := by
  obtain ⟨h₁,_,h₂⟩ := joinMass_basic hm a 0
  have h₃ := stableCost_bound hm a 0
  have h₄ := stableCost_bound hm (bits (m+1)) (bits (m+1))
  have h₅ : joinMass m (bits (m+1)) (bits (m+1)) ≤ 3*joinMass m a 0 := by
    unfold joinMass
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m
      (show bits (m+1)+bits (m+1)+bits (m+1)+1 ≤ 3*(a+0+bits (m+1)+1) by omega))).trans_eq
        (by ring)
  have h₆ : tallySpan a (bits (m+1)) * (m-1) ≤ 10*(m*(a+0+bits (m+1)+1)) := by
    rw [Nat.mul_comm,Nat.mul_left_comm 10]
    exact Nat.mul_le_mul (by omega) (by unfold tallySpan incrementCost;omega)
  unfold letterRankSize innerRankSize tallyCost
  omega

theorem count_letters_width (hm : 2≤m) (hk : k≤2*m) :
    bits (k+1) ≤ 2*bits (m+1) := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
  rw [two_mul,pow_add]
  exact (show k+1 ≤ (m+1)*(m+1) by nlinarith).trans
    (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))

theorem ledger_mass (hm : 2≤m) (hd : 2≤D) (hk : k≤2*m)
    (ha : a+b ≤ bits D+bits (m+1)) :
    joinMass k a b ≤ 40*packetVolume m D := by
  have h₁ := count_letters_width hm hk
  have h₂ : 1 ≤ bits D := Nat.clog_pos (by decide) hd
  have h₃ := scanPos hm
  have h₄ := Nat.le_mul_of_pos_right (bits D) h₃
  have h₅ := Nat.le_mul_of_pos_left (bits (m+1)) h₂
  have h₆ : a+b+bits (k+1)+1 ≤ 5*(bits D*bits (m+1)) := by omega
  have ht := Nat.mul_le_mul (Nat.mul_le_mul hk h₆) (Nat.pow_le_pow_left h₁ 2)
  refine ht.trans ?_
  change _ ≤ 40 * (m * bits D * bits (m+1)^4)
  refine Eq.trans_le (b:=40 * (m * bits D * bits (m+1)^3)) (by ring) ?_
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h₃ (by decide)))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Bound
section

/-! # Explicit uniform ledger machine bound on gates and maximum physical wires -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ} {H : ℕ → ℕ → ℕ}

theorem ledger_dimensions (hm : 2≤m) (hd : 2≤D) :
    2 ≤ packetVolume m D ∧ digitLength m D ≤ packetVolume m D ∧
      rankedLength m D ≤ 3*packetVolume m D := by
  obtain ⟨h₁,_,h₂⟩ := packet_counts hm hd
  have hh := (packet_hardware hm hd).2.2.1
  have h₃ : digitLength m (min m D) ≤ packetVolume m D :=
    (Nat.mul_le_mul_left _ (Nat.clog_mono_right _ (min_le_right m D))).trans h₁
  exact ⟨hm.trans h₂,h₁,by unfold rankedLength;omega⟩

theorem ledger_body_bound (hm : 2≤m) (hd : 2≤D) :
    ledgerGatherSize m D + (2+ledgerScatterSize m D) ≤ 15000*packetVolume m D := by
  have h₁ := (letterRank_bound hm (bits D)).trans (Nat.mul_le_mul_left _
    (ledger_mass hm hd (by omega) (by omega)))
  have h₂ := (ledgerExact_bound (show 2≤m+min m D by omega) (bits (m+1)) (bits D)).trans
    (Nat.mul_le_mul_left _ (ledger_mass hm hd (by omega) (by omega)))
  have h₃ := (ledgerExact_bound (show 2≤min m D+m by omega) (bits (m+1)) (bits D)).trans
    (Nat.mul_le_mul_left _ (ledger_mass hm hd (by omega) (by omega)))
  have h₄ := (ledger_dimensions hm hd).1
  unfold ledgerGatherSize ledgerPrep ledgerScatterSize
  omega

theorem ledgerMachine_bound (hm : 2≤m) (hd : 2≤D) :
    (ledgerMachine hm hd).length ≤ 190000*packetVolume m D ∧
      ledgerSpace m D ≤ 16000*packetVolume m D := by
  have ht : (ledgerMachine hm hd).length ≤
      12*(ledgerGatherSize m D + (2+ledgerScatterSize m D)) + digitLength m D + 2*rankedLength m D :=
    codec_fee (ledgerTo hm hd) (ledgerFrom hm hd)
  obtain ⟨ha,hb,hc⟩ := ledger_dimensions hm hd
  have hh := ledger_body_bound hm hd
  constructor
  · exact ht.trans (by omega)
  · unfold ledgerSpace
    omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Conversion
section

/-! # Uniform reversible alphabet compression, exact on all superpositions -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ} {H : ℕ → ℕ → ℕ}

def ledgerRequest (m D : ℕ) := request m (D-2)
def ledgerDimension (q : ℕ) := q.unpair.2+2
def ledgerFamilySize (q : ℕ) := ledgerSpace (degree q) (ledgerDimension q)
theorem ledgerDimension_ge (q : ℕ) : 2 ≤ ledgerDimension q := Nat.le_add_left ..

theorem ledgerRequest_eq (hm : 2≤m) (hd : 2≤D) :
    degree (ledgerRequest m D)=m ∧ ledgerDimension (ledgerRequest m D)=D := by
  refine ⟨(decode hm _).1,?_⟩
  simp [ledgerRequest,ledgerDimension,request,Nat.sub_add_cancel hd]

theorem ledgerRequest_fast : Fast (fun a : ℕ × ℕ => ledgerRequest a.1 a.2) := by
  have hp := fast_id (α:=ℕ×ℕ)
  have h : Fast (fun a : ℕ × ℕ => a.2-2) := nat_sub.comp (hp.snd.pair (fast_const 2))
  exact paired_binary (g:=request) request_fast hp.fst h

theorem ledgerDimension_fast : Fast ledgerDimension := nplus TMPair.unpair.snd (fast_const 2)

def ledgerFamily (q : ℕ) : Circuit (ledgerFamilySize q) :=
  ledgerMachine (degree_ge q) (ledgerDimension_ge q)

theorem ledgerFamily_print : Uniform parameters ledgerFamilySize ledgerFamily :=
  ledgerMachine_print degree_fast ledgerDimension_fast degree_ge ledgerDimension_ge

def LedgerPair (m D : ℕ) (U : Circuit (ledgerSpace m D)) : Prop :=
  ∀ α : Tableaux.Word m D → ℂ,
    let x := ReachPad (digitFits m D) (∑ y, α y • ket (code (digitInput y)))
    let z := ReachPad (rankedFits m D) (∑ y, α y • ket (code (digitCompressed y)))
    run U x = z ∧ run (dagger U) z = x

theorem ledger_conversion :
    Fast (fun a : ℕ × ℕ => ledgerRequest a.1 a.2) ∧
    Fast ledgerFamilySize ∧ Uniform parameters ledgerFamilySize ledgerFamily ∧
    Uniform parameters ledgerFamilySize (fun q => dagger (ledgerFamily q)) ∧
    (∀ m D : ℕ, 2≤m → 2≤D →
      degree (ledgerRequest m D)=m ∧ ledgerDimension (ledgerRequest m D)=D) ∧
    ∀ q : ℕ, (ledgerFamily q).length ≤ 190000 * packetVolume (degree q) (ledgerDimension q) ∧
      (dagger (ledgerFamily q)).length ≤ 190000 * packetVolume (degree q) (ledgerDimension q) ∧
      ledgerFamilySize q ≤ 16000 * packetVolume (degree q) (ledgerDimension q) ∧
      LedgerPair (degree q) (ledgerDimension q) (ledgerFamily q) := by
  refine ⟨ledgerRequest_fast,ledgerSpace_fast degree_fast ledgerDimension_fast,ledgerFamily_print,
    TMAdjoint.uniform_dagger ledgerFamily_print,fun _ _ => ledgerRequest_eq,?_⟩
  intro q
  obtain ⟨hh,hk⟩ := ledgerMachine_bound (degree_ge q) (ledgerDimension_ge q)
  exact ⟨hh,by rw [dagger_cost]; exact hh,hk,ledgerMachine_exact (degree_ge q) (ledgerDimension_ge q)⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Numbers
section

/-! # Addressed binary arithmetic on cells and level numbers -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

theorem read_index {P : ℕ → ℕ} (hi : i ≤ m) (hv : Encodes v (digits m) P i) :
    Encodes v (digits m) P (idx m i).val := by rw [idx_val hi];exact hv

theorem fetch_index {P : ℕ → ℕ} (hi : i ≤ m)
    (hv : Encodes v (digits m) P (idx m i).val) : Encodes v (digits m) P i := by
  rwa [idx_val hi] at hv

theorem combine_keys {P Q : ℕ → ℕ} {x y : Word w}
    (hx : Encodes v w P x.val) (hy : Encodes v w Q y.val) :
    Encodes v (w+w) (joinAt w Q P) (LabelConversion.combine (x,y)).val := by
  change Encodes _ _ _ (2^w*x.val + y.val)
  rw [Nat.add_comm (2^w*x.val)]
  exact join_value y.isLt hy hx

theorem gridAddress_key (hh : h ≤ m) {P Q : ℕ → ℕ} {r j : Fin h}
    (hr : Encodes v (digits m) P r.val) (hj : Encodes v (digits m) Q j.val) :
    Encodes v (digits m+digits m) (joinAt (digits m) Q P) (rowKey m r j).val :=
  combine_keys (read_index (r.isLt.le.trans hh) hr) (read_index (j.isLt.le.trans hh) hj)

theorem grid_coord (z : Fin (h*h)) :
    (coord z).1.val = z.val/h ∧ (coord z).2.val = z.val%h := by
  obtain ⟨⟨r,k⟩,rfl⟩ := finProdFinEquiv.surjective z
  change (coord (slot r k)).1.val = (k.val+h*r.val)/h ∧
    (coord (slot r k)).2.val = (k.val+h*r.val)%h
  rw [LabelConversion.coord_slot,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt k.isLt),
    Nat.div_eq_of_lt k.isLt,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.isLt]
  exact ⟨rfl,rfl⟩

def gridQuestions (z m h i : ℕ) :=
  joinAt (digits m) (fixedWord z (i%h)) (fixedWord z (i/h))

theorem gridQuestions_ready (z m h : ℕ) :
    Available (z+2) (h*h) (digits m+digits m) (gridQuestions z m h) :=
  fun _ _ => join_safe (fixedWord_safe _ _ _) (fixedWord_safe _ _ _)

theorem gridQuestions_read (hh : h ≤ m) (hz : FixedPair v z) :
    WordBank v (gridQuestions z m h) (queries m h) := by
  intro i
  apply gridAddress_key hh
  · rw [(grid_coord i).1];exact fixedWord_run hz _ _
  · rw [(grid_coord i).2];exact fixedWord_run hz _ _

theorem gridQuestions_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) :
    BinaryBank (fun q => gridQuestions (l q) (f q) (c q)) :=
  fun {_} hi {_} hj => joinAt_fast (bits_small.binary.comp hf)
    (fixedWord_fast hl (TMDiv.nat_mod.comp (hi.pair hc)))
    (fixedWord_fast hl (TMDiv.nat_div.comp (hi.pair hc))) hj

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Updates
section

/-! # Interleaved initial rows and shifted column endpoints for the occupied-level GT queries -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

def CellBanks (v : ℕ → Bool) (G : LabelConversion.Layout m h) (X Y A : DataBank) :=
  WordBank v X G.rows ∧ WordBank v Y G.columns ∧ WordBank v A G.ranks

def CellBanksReady (n m : ℕ) (X Y A : DataBank) :=
  Available n m (digits m) X ∧ Available n m (digits m) Y ∧ Available n m (digits m) A

def endpointAt (n m i : ℕ) := incrementAddr (n+2+incrementCost (digits m)*i)
def endpointCost (m : ℕ) := 2+incrementCost (digits m)*m
def endpointRows (n m : ℕ) (Y : DataBank) :=
  concatAt 2 firstPair (tile (incrementCost (digits m))
    (fun i => incrementRows (n+2+incrementCost (digits m)*i) (Y i)))

theorem endpoint_safe (hy : Available n m (digits m) Y) :
    Live n (endpointCost m) (endpointRows n m Y) := by
  apply concat_safe (firstPair_safe _)
  apply tile_safe
  intro i hi
  exact increment_safe ((hy i hi).weaken (by omega))

theorem endpoint_before (n m : ℕ) :
    Available (n+endpointCost m) m (digits m) (endpointAt n m) := by
  intro i hi
  refine (increment_before (n+2+incrementCost (digits m)*i) (digits m)).weaken ?_
  rw [endpointCost,← Nat.add_assoc,Nat.add_assoc (n+2),← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _

theorem endpoint_read (hy : WordBank v Y G.columns)
    (hs : Runs n (endpointCost m) (endpointRows n m Y) v) (i : Fin m) :
    Encodes v (digits m) (endpointAt n m i.val) (idx m (G.column i+1)).val := by
  have he := increment_action (r:=G.columns i) (hy i) (tile_run (concat_run hs).2 i.val i.isLt)
  have hc := (G.column_le i).trans i.isLt.le
  have h : SmallValid.incr (G.columns i) = idx m (G.column i+1) := by
    apply Fin.ext
    change ((idx m (G.column i)).val+1)%2^digits m = _
    rw [idx_val hc]
    rfl
  rw [h] at he
  exact he

def levelKeys (z m h : ℕ) (X A : DataBank) :=
  mixBanks h (fun r => joinAt (digits m) (fixedWord z 0) (fixedWord z r))
    (fun i => joinAt (digits m) (A i) (X i))

def levelData (n m h : ℕ) :=
  mixBanks h (fun _ => fixedWord n 0) (endpointAt n m)

theorem levelInputs_ready (hU : CellBanksReady n m X Y A) (h : ℕ) :
    ReadyRows (n+endpointCost m) (digits m+digits m) (digits m) (h+m)
      (levelKeys n m h X A) (levelData n m h) := by
  have hp : n+2 ≤ n+endpointCost m := by unfold endpointCost;omega
  refine ⟨mixBanks_ready (fun r _ => ?_) (fun i hi => ?_),
    mixBanks_ready (fun _ _ => (fixedWord_safe n _ _).weaken hp) (endpoint_before n m)⟩
  · exact (join_safe (fixedWord_safe _ _ _) (fixedWord_safe _ _ _)).weaken hp
  · exact (join_safe (hU.2.2 i hi) (hU.1 i hi)).weaken (Nat.le_add_right ..)

theorem levelInputs_read (hh : h ≤ m) (hU : CellBanks v G X Y A)
    (hs : Runs n (endpointCost m) (endpointRows n m Y) v) :
    RecordInputs v G.updates (levelKeys n m h X A) (levelData n m h) := by
  have hz := firstPair_run (concat_run hs).1
  intro i
  cases i using Fin.addCases with
  | left r =>
    simp only [LabelConversion.Layout.updates,Fin.append_left,levelKeys,levelData,
      mixBanks,Fin.val_castAdd,if_pos r.isLt]
    exact ⟨gridAddress_key hh (fixedWord_run hz _ _) (fixedWord_run hz _ _),
      read_index (Nat.zero_le _) (fixedWord_run hz _ _)⟩
  | right i =>
    simp only [LabelConversion.Layout.updates,Fin.append_right,levelKeys,levelData,mixBanks,
      Fin.val_natAdd,if_neg (Nat.not_lt.mpr (Nat.le_add_right h i.val)),Nat.add_sub_cancel_left]
    exact ⟨combine_keys (x:=G.rows i) (y:=G.ranks i) (hU.1 i) (hU.2.2 i),
      endpoint_read hU.2.1 hs i⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Load
section

/-! # Producing all row-major GT lengths by one exact predecessor query -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

def loadGTSize (m h : ℕ) :=
  endpointCost m + ledgerJoinSize (h+m) (h*h) (digits m+digits m) (digits m)

def loadGTRows (n m h : ℕ) (X Y A : DataBank) :=
  concatAt (endpointCost m) (endpointRows n m Y)
    (ledgerJoinRows (n+endpointCost m) (h+m) (h*h) (digits m+digits m) (digits m)
      (levelKeys n m h X A) (levelData n m h) (gridQuestions n m h))

def loadGTBank (n m h : ℕ) (X A : DataBank) :=
  ledgerJoinBank (n+endpointCost m) (h+m) (h*h) (digits m+digits m) (digits m)
    (levelKeys n m h X A) (levelData n m h) (gridQuestions n m h)

theorem loadGT_ready (n m h : ℕ) :
    Available (n+endpointCost m) (h*h) (digits m+digits m) (gridQuestions n m h) :=
  lift_bank (gridQuestions_ready n m h) (by unfold endpointCost;omega)

theorem loadGT_safe (hU : CellBanksReady n m X Y A) (h : ℕ) :
    Live n (loadGTSize m h) (loadGTRows n m h X Y A) :=
  concat_safe (endpoint_safe hU.2.1)
    (ledgerJoin_safe (levelInputs_ready hU h) (loadGT_ready n m h))

theorem loadGT_before (hU : CellBanksReady n m X Y A) (h : ℕ) :
    Available (n+loadGTSize m h) (h*h) (digits m) (loadGTBank n m h X A) := by
  rw [loadGTSize,← Nat.add_assoc]
  exact (ledgerJoin_before (levelInputs_ready hU h) (loadGT_ready n m h)).2

theorem loadGT_action (hh : h≤m) (hU : CellBanks v G X Y A)
    (hs : Runs n (loadGTSize m h) (loadGTRows n m h X Y A) v) :
    WordBank v (loadGTBank n m h X A) G.grid := by
  obtain ⟨ha,hb⟩ := concat_run hs
  have hz := firstPair_run (concat_run ha).1
  have hu := (ledgerJoin_action (levelInputs_read hh hU ha) (gridQuestions_read hh hz) hb).1
  rw [G.read_grid hh] at hu
  exact hu

theorem endpointCost_fast (hf : Fast f) :
    Fast (fun q => endpointCost (f q)) :=
  nplus (fast_const 2) (nprod (incrementCost_fast (bits_small.binary.comp hf)) hf)

theorem endpointAt_fast (hl : Fast l) (hf : Fast f) :
    BinaryBank (fun q => endpointAt (l q) (f q)) :=
  fun {_} hi {_} hj => incrementAddr_fast (nplus (nplus hl (fast_const 2))
    (nprod (incrementCost_fast (bits_small.binary.comp hf)) hi)) hj

theorem endpointRows_fast (hl : Fast l) (hf : Fast f) (hT : BinaryBank T) :
    TableRows (fun q => endpointRows (l q) (f q) (T q)) := by
  intro i hi
  apply concat_fast (fast_const 2) firstPair_fast _ hi
  intro j hj
  apply tile_fast (incrementCost_fast (bits_small.binary.comp hf)) hj
  intro k i hk hi
  exact incrementRows_fast (nplus (nplus hl (fast_const 2))
    (nprod (incrementCost_fast (bits_small.binary.comp hf)) hk)) (hT hk) hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Load TM
section

/-! # Binary addressing of all updates, queries and packed row endpoints -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

theorem levelKeys_fast (hl : Fast l) (hf : Fast f) (hc : Fast c)
    (hS : BinaryBank S) (hR : BinaryBank R) :
    BinaryBank (fun q => levelKeys (l q) (f q) (c q) (S q) (R q)) := by
  intro i hi j hj
  have hw := bits_small.binary.comp hf
  exact mixBanks_fast (B:=fun q r => joinAt (digits (f q))
      (fixedWord (l q) 0) (fixedWord (l q) r))
    (D:=fun q r => joinAt (digits (f q)) (R q r) (S q r)) hc
    (fun {_} h₁ {_} h₂ => joinAt_fast hw (fixedWord_fast hl (fast_const 0))
      (fixedWord_fast hl h₁) h₂)
    (fun {_} h₁ {_} h₂ => joinAt_fast hw (hR h₁) (hS h₁) h₂) hi hj

theorem levelData_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) :
    BinaryBank (fun q => levelData (l q) (f q) (c q)) :=
  fun {_} hi {_} hj => mixBanks_fast (B:=fun q _ => fixedWord (l q) 0) hc
    (fun {_} _ {_} hb => fixedWord_fast hl (fast_const 0) hb) (endpointAt_fast hl hf) hi hj

theorem loadGTSize_fast (hf : Fast f) (hc : Fast c) :
    Fast (fun q => loadGTSize (f q) (c q)) :=
  nplus (endpointCost_fast hf) (ledgerJoinSize_fast (nplus hc hf) (nprod hc hc)
    (nplus (bits_small.binary.comp hf) (bits_small.binary.comp hf)) (bits_small.binary.comp hf))

theorem loadGTRows_fast (hl : Fast l) (hf : Fast f) (hc : Fast c)
    (hS : BinaryBank S) (hT : BinaryBank T) (hR : BinaryBank R) :
    TableRows (fun q => loadGTRows (l q) (f q) (c q) (S q) (T q) (R q)) := by
  intro i hi
  have hw := bits_small.binary.comp hf
  exact concat_fast (endpointCost_fast hf) (endpointRows_fast hl hf hT)
    (ledgerJoinRows_fast (nplus hl (endpointCost_fast hf)) (nplus hc hf) (nprod hc hc)
      (nplus hw hw) hw (levelKeys_fast hl hf hc hS hR) (levelData_fast hl hf hc)
      (gridQuestions_fast hl hf hc)) hi

theorem loadGTBank_fast (hl : Fast l) (hf : Fast f) (hc : Fast c)
    (hS : BinaryBank S) (hR : BinaryBank R) :
    BinaryBank (fun q => loadGTBank (l q) (f q) (c q) (S q) (R q)) := by
  intro i hi j hj
  have hw := bits_small.binary.comp hf
  exact ledgerJoinBank_fast (nplus hl (endpointCost_fast hf)) (nplus hc hf) (nprod hc hc)
    (nplus hw hw) hw (levelKeys_fast hl hf hc hS hR) (levelData_fast hl hf hc)
      (gridQuestions_fast hl hf hc) hi hj

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Record
section

/-! # Binary extraction of the compact row, column and letter records -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

open LabelConversion (raw Tableau actual cellInput output symbols Cells GT Record)
variable {J : Tableau m D}

theorem read_parts {α β : Type} [Encoding α] [Encoding β] {x : α} {y : β}
    {U : ℕ → ℕ} (h : Reads v U (code (x,y))) :
    Reads v U (code x) ∧ Reads v (beyond (width α) U) (code y) := by
  rw [pair_join] at h
  exact ⟨fun i => (h (NandCompiler.left _ _ i)).trans (NandCompiler.join_left _ _ i),
    fun i => (h (NandCompiler.right _ _ i)).trans (NandCompiler.join_right _ _ i)⟩

abbrev gridRecordWidth (m D : ℕ) := bits m+bits m+bits D
abbrev compactCellsSize (m D : ℕ) := m*gridRecordWidth m D
def cellPorts (m D : ℕ) := wordAt 0 (gridRecordWidth m D)
def symbolPorts (m D : ℕ) := placeBank (bits m+bits m) (cellPorts m D)
def rowPorts (m D : ℕ) := highBank (compactCellsSize m D) (bits m) (cellPorts m D)
def colPorts (m D : ℕ) := highBank (compactCellsSize m D) (bits m)
  (placeBank (bits m) (cellPorts m D))

theorem cellPorts_available (m D : ℕ) :
    Available (compactCellsSize m D) m (gridRecordWidth m D) (cellPorts m D) :=
  lift_bank (wordAt_before 0 m _) (by rw [Nat.zero_add])

theorem symbolPorts_available (m D : ℕ) :
    Available (compactCellsSize m D) m (bits D) (symbolPorts m D) :=
  fun i hi => (split_safe (cellPorts_available m D i hi)).2

theorem cellPorts_ready (m D : ℕ) :
    Available (compactCellsSize m D+2) m (digits m) (rowPorts m D) ∧
      Available (compactCellsSize m D+2) m (digits m) (colPorts m D) := by
  have hh := lift_bank (cellPorts_available m D) (Nat.le_add_right _ 2)
  have hr := Nat.lt_add_of_pos_right (n:=compactCellsSize m D) (show 0<2 by decide)
  exact ⟨highBank_safe hr (fun i hi => (split_safe (split_safe (hh i hi)).1).1) _,
    highBank_safe hr (fun i hi => (split_safe (split_safe (hh i hi)).1).2) _⟩

theorem symbolPorts_read (hU : AtBits v 0 (code (cellInput J))) :
    storesLetters v (symbolPorts m D) (symbols J) :=
  fun i => (reads_word (fin_numbered (symbols J i))).mp (read_parts (packed_at hU i)).2

theorem cellPorts_read (hU : AtBits v 0 (code (cellInput J)))
    (hz : FixedPair v (compactCellsSize m D)) :
    WordBank v (rowPorts m D) (actual J).rows ∧ WordBank v (colPorts m D) (actual J).columns := by
  have h₀ (i : Fin m) := read_parts (read_parts (packed_at hU i)).1
  constructor
  · intro i
    have he := (reads_word (fin_numbered (raw J i).1.1)).mp (h₀ i).1
    exact read_index (raw J i).1.1.isLt.le (zeroPad_read hz he
      ((raw J i).1.1.isLt.trans_le (Nat.le_pow_clog (by decide) _)) _)
  · intro i
    have he := (reads_word (fin_numbered (raw J i).1.2)).mp (h₀ i).2
    rw [LabelConversion.Layout.columns,LabelConversion.actual_column]
    exact read_index (raw J i).1.2.isLt.le (zeroPad_read hz he
      ((raw J i).1.2.isLt.trans_le (Nat.le_pow_clog (by decide) _)) _)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Forward
section

/-! # Generated forward GT conversion for every semi-standard tableau -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

open LabelConversion (raw Tableau actual cellInput output symbols Cells GT Record)
variable {J : Tableau m D}

def rankPorts (m D : ℕ) :=
  ledgerRank (compactCellsSize m D) m D (symbolPorts m D)
def frontSpace (m D : ℕ) := compactCellsSize m D + ledgerGatherSize m D
def gridForwardCount (m D : ℕ) := ledgerGatherSize m D + loadGTSize m (min m D)

theorem gridFront_room (m D : ℕ) : compactCellsSize m D+2 ≤ frontSpace m D := by
  unfold frontSpace ledgerGatherSize ledgerPrep;omega

theorem gridFront_ready (m D : ℕ) :
    CellBanksReady (frontSpace m D) m (rowPorts m D) (colPorts m D) (rankPorts m D) :=
  ⟨lift_bank (cellPorts_ready m D).1 (gridFront_room m D),
    lift_bank (cellPorts_ready m D).2 (gridFront_room m D),
    (ledgerGather_before (symbolPorts_available m D)).1⟩

theorem gridFront_read (hU : AtBits v 0 (code (cellInput J)))
    (hs : Runs (compactCellsSize m D) (ledgerGatherSize m D)
      (ledgerGatherRows (compactCellsSize m D) m D (symbolPorts m D)) v) :
    CellBanks v (actual J) (rowPorts m D) (colPorts m D) (rankPorts m D) ∧
    storesLedger v (ledgerGatherFlag (compactCellsSize m D) m D)
      (ledgerGatherBank (compactCellsSize m D) m D) (symbols J) := by
  have hz := firstPair_run (concat_run (concat_run hs).1).1
  obtain ⟨hr,hc⟩ := cellPorts_read hU hz
  obtain ⟨ht,hf⟩ := ledgerGather_action (symbolPorts_read hU) hs
  refine ⟨⟨hr,hc,?_⟩,hf⟩
  intro i
  rw [LabelConversion.Layout.ranks,LabelConversion.actual_ranks]
  exact ht i

def gridForwardOut (m D : ℕ) :=
  joinAt (width (Ledger m D))
    (ledgerPort D (ledgerGatherFlag (compactCellsSize m D) m D)
      (ledgerGatherBank (compactCellsSize m D) m D))
    (interleave (digits m) (loadGTBank (frontSpace m D) m (min m D)
      (rowPorts m D) (rankPorts m D)))

theorem gridForward_ready (m D : ℕ) :
    Accepts (compactCellsSize m D+gridForwardCount m D) (width (GT m D)) (gridForwardOut m D) := by
  obtain ⟨_,ha,hb⟩ := ledgerGather_before (symbolPorts_available m D)
  rw [gridForwardCount,← Nat.add_assoc]
  have ht : width (GT m D) = width (Ledger m D)+(min m D*min m D)*digits m := by
    rw [LabelConversion.output_width,ledgerWidth]
  rw [ht]
  exact join_safe ((ledgerPort_safe ha hb).weaken (Nat.le_add_right ..))
    (interleave_safe (loadGT_before (gridFront_ready m D) (min m D)))

def gridForward (hm : 2≤m) (hd : 2≤D) : BinaryMap (compactCellsSize m D) (width (GT m D)) where
  count := gridForwardCount m D
  rows := concatAt (ledgerGatherSize m D)
    (ledgerGatherRows (compactCellsSize m D) m D (symbolPorts m D))
    (loadGTRows (frontSpace m D) m (min m D) (rowPorts m D) (colPorts m D) (rankPorts m D))
  out := gridForwardOut m D
  pos := by
    rw [LabelConversion.output_width]
    have hr : 0<min m D := by omega
    positivity
  safe := concat_safe (ledgerGather_safe (symbolPorts_available m D))
    (loadGT_safe (gridFront_ready m D) (min m D))
  ready := gridForward_ready _ _

theorem gridForward_action (hm : 2≤m) (hd : 2≤D) (J : Tableau m D) :
    ComputesBits (gridForward hm hd) (code (cellInput J)) (code (output J)) := by
  intro v hv hs
  unfold gridForward at hs
  dsimp only [gridForwardCount] at hs
  obtain ⟨ha,hb⟩ := concat_run hs
  obtain ⟨hx,hy⟩ := gridFront_read hv ha
  have hg := loadGT_action (min_le_left m D) hx hb
  exact (ledger_write hy).paired (packed_words_out hg)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Forward TM
section

/-! # One binary description of the complete forward GT converter -/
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

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

open LabelConversion (raw Tableau actual cellInput output symbols Cells GT Record)
variable {J : Tableau m D}

theorem compactCellsSize_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => compactCellsSize (f q) (g q)) :=
  nprod hf (nplus (nplus (index_fast.comp hf) (index_fast.comp hf)) (index_fast.comp hg))

theorem cellPorts_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => cellPorts (f q) (g q)) :=
  fun {_} hi {_} hj => wordAt_fast (fast_const 0)
    (nplus (nplus (index_fast.comp hf) (index_fast.comp hf)) (index_fast.comp hg)) hi hj

theorem symbolPorts_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => symbolPorts (f q) (g q)) :=
  fun {_} hi {_} hj => placeBank_fast (nplus (index_fast.comp hf) (index_fast.comp hf))
    (cellPorts_fast hf hg) hi hj

theorem rowPorts_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => rowPorts (f q) (g q)) :=
  fun {_} hi {_} hj => highBank_fast (compactCellsSize_fast hf hg)
    (index_fast.comp hf) (cellPorts_fast hf hg) hi hj

theorem colPorts_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => colPorts (f q) (g q)) :=
  fun {_} hi {_} hj => highBank_fast (compactCellsSize_fast hf hg)
    (index_fast.comp hf) (placeBank_fast (index_fast.comp hf) (cellPorts_fast hf hg)) hi hj

theorem rankPorts_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => rankPorts (f q) (g q)) :=
  fun {_} hi {_} hj => ledgerRank_fast (compactCellsSize_fast hf hg) hf hg
    (symbolPorts_fast hf hg) hi hj

theorem frontSpace_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => frontSpace (f q) (g q)) :=
  nplus (compactCellsSize_fast hf hg) (ledgerGatherSize_fast hf hg)

theorem gridForwardCount_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => gridForwardCount (f q) (g q)) :=
  nplus (ledgerGatherSize_fast hf hg) (loadGTSize_fast hf (min_binary hf hg))

theorem gridForwardOut_fast (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => gridForwardOut (f q) (g q)) :=
  fun {_} hi => joinAt_fast (ledgerWidth_fast hf hg)
    (ledgerPort_fast hg (ledgerGatherFlag_fast (compactCellsSize_fast hf hg) hf hg)
      (ledgerGatherBank_fast (compactCellsSize_fast hf hg) hf hg))
    (interleave_fast (bits_small.binary.comp hf)
      (loadGTBank_fast (frontSpace_fast hf hg) hf (min_binary hf hg)
        (rowPorts_fast hf hg) (rankPorts_fast hf hg))) hi

theorem gridForward_print (hf : Fast f) (hg : Fast g)
    (hm : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => gridForward (hm q) (hd q)) := by
  have ht := hf.comp TMPair.unpair.fst
  have hu := hg.comp TMPair.unpair.fst
  refine ⟨gridForwardCount_fast hf hg,?_,fun {_} hi => gridForwardOut_fast ht hu hi⟩
  intro i hi
  exact concat_fast (ledgerGatherSize_fast ht hu)
    (ledgerGatherRows_fast (compactCellsSize_fast ht hu) ht hu (symbolPorts_fast ht hu))
    (loadGTRows_fast (frontSpace_fast ht hu) ht (min_binary ht hu) (rowPorts_fast ht hu)
      (colPorts_fast ht hu) (rankPorts_fast ht hu)) hi

theorem packedGT_width_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => width (GT (f q) (g q))) := by
  simp only [LabelConversion.output_width]
  have hr := min_binary hf hg
  exact nplus (nprod hr (nplus (fast_const 1) (index_fast.comp hg)))
    (nprod (nprod hr hr) (bits_small.binary.comp hf))

end FourierSchur.SmallUniform

end
end
