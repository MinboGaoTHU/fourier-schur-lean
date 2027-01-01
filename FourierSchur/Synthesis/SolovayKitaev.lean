import FourierSchur.SchurTransform.TrimmingCircuit
import FourierSchur.MatrixMultiplication.RationalRank
import FourierSchur.Arithmetic.ModularOperations

-- SK Dictionary
section

/-! # Finite lists for the local approximation step of A.6 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKDictionary
open Model Library SpecialLibrary SKScales
variable {n : ℕ} {G : Alphabet}

abbrev Table (n : ℕ) := List (Circuit n)
def SU (U : UnitaryOn n) := LinearMap.det U.toLinearEquiv.toLinearMap = 1
def Valid (G : Alphabet) (D : Table n) (b : ℕ) : Prop :=
  ∀ c ∈ D, Allowed G c ∧ SU (run c) ∧ c.length ≤ b
def Covers (D : Table n) (ρ ε : ℝ) : Prop :=
  ∀ U : UnitaryOn n, SU U → (∀ x, ‖x‖ = 1 → ‖U x - x‖ ≤ ρ) →
    ∃ c ∈ D, Near (run c) U ε
def Net (D : Table n) (k : ℕ) : Prop := Covers D (r k) (r k / 2^16)

def combine (D E : Table n) : Table n :=
  D.flatMap fun c => E.map fun d => c ++ d

theorem mem_combine {D E : Table n} {w : Circuit n} :
    w ∈ combine D E ↔ ∃ c ∈ D, ∃ d ∈ E, c ++ d = w := by
  simp only [combine,List.mem_flatMap,List.mem_map]

theorem residual {U V : UnitaryOn n} (hu : SU U) (hv : SU V) : SU (V.symm.trans U) := by
  have hi := LinearEquiv.det_mul_det_symm V.toLinearEquiv
  unfold SU at *
  rw [hv,one_mul] at hi
  change LinearMap.det (U.toLinearEquiv.toLinearMap.comp V.symm.toLinearEquiv.toLinearMap) = 1
  rw [LinearMap.det_comp,hu,one_mul]
  exact hi

theorem concat {c d : Circuit n} (hc : SU (run c)) (hd : SU (run d)) : SU (run (c++d)) := by
  have eq : run (c++d) = (run c).trans (run d) := LinearIsometryEquiv.ext (run_append c d)
  rw [eq]
  change LinearMap.det ((run d).toLinearEquiv.toLinearMap.comp (run c).toLinearEquiv.toLinearMap) = 1
  unfold SU at hc hd
  rw [LinearMap.det_comp,hd,hc,one_mul]

theorem complete {c d : Circuit n} {U : UnitaryOn n} {ε : ℝ}
    (h : Near (run d) ((run c).symm.trans U) ε) : Near (run (c++d)) U ε := by
  intro x hx
  have ht := h (run c x) (by rw [LinearIsometryEquiv.norm_map,hx])
  rw [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply] at ht
  rw [run_append]
  exact ht

variable {D E F : Table n} {b d f : ℕ}

theorem Valid.combine_tables (hD : Valid G D b) (hE : Valid G E d) :
    Valid G (combine D E) (b+d) := by
  intro w hw
  obtain ⟨c,hc,e,he,rfl⟩ := mem_combine.mp hw
  obtain ⟨ca,cs,cl⟩ := hD c hc
  obtain ⟨ea,es,el⟩ := hE e he
  exact ⟨DensePhysical.allowed_append ca ea,concat cs es,by rw [List.length_append]; omega⟩

theorem Covers.chain {a t u v : ℝ} (hD : Covers D a t) (hE : Covers E u v)
    (hd : Valid G D b) (ht : t ≤ u) : Covers (combine D E) a v := by
  intro U hu hU
  obtain ⟨c,hc,ec⟩ := hD U hu hU
  have hres := residual hu (hd c hc).2.1
  obtain ⟨e,he,ee⟩ := hE _ hres fun x hx => (SKStepCore.residual_error ec x hx).trans ht
  exact ⟨c++e,mem_combine.mpr ⟨c,hc,e,he,rfl⟩,complete ee⟩

def triple (D E F : Table n) := combine D (combine E F)

theorem triples {l : ℕ} (hl : 2 ≤ l) (hd : Valid G D b) (he : Valid G E d)
    (hD : Net D (l-2)) (hE : Net E (l+14)) (hF : Net F (l+30)) :
    Covers (triple D E F) (4*r l) (r l / 2^46) := by
  unfold Net at *
  rw [coarser l hl] at hD
  rw [shift] at hE hF
  have h := hD.chain (hE.chain hF he (by linarith)) hd (by linarith)
  rw [show r l / 2^46 = (r l / 2^30) / 2^16 by ring]
  exact h

end FourierSchur.SKDictionary

end
end

-- SK Readout
section

/-! # Comparing special-unitary words by their fixed-point matrix entries -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKReadout
open Model Generation SpecialLibrary SKScales
open scoped Matrix.Norms.L2Operator

variable {n p : ℕ} {U V : UnitaryOn n}

theorem matrix_eq (A : UnitaryOn n) (x : Space n) :
    Matrix.toEuclideanLin (Matrix.of (entry n A)) x = A x := by
  have hx : ∑ i, x i • EuclideanSpace.single i (1:ℂ) = x := by
    apply PiLp.ext
    intro i
    simp [WithLp.ofLp_sum,Finset.sum_apply,Pi.single_apply]
  apply PiLp.ext
  intro i
  change ∑ j, entry n A i j * x j = A x i
  conv_rhs => rw [← hx,map_sum,WithLp.ofLp_sum,Finset.sum_apply]
  simp [map_smul,PiLp.smul_apply,entry,mul_comm]

theorem entry_near (hn : n ≤ 3) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ i j, ‖entry n U i j - entry n V i j‖ ≤ ε) : Near U V (8 * ε) := by
  intro x hx
  let A := Matrix.of (entry n U)
  let B := Matrix.of (entry n V)
  have hcard : (Fintype.card (Bits n) : ℝ) ≤ 8 := by
    have h' : (2:ℕ)^n ≤ 8 := Nat.pow_le_pow_right (by decide) hn
    simpa [Bits] using (Nat.cast_le (α := ℝ)).mpr h'
  rw [← matrix_eq U x,← matrix_eq V x,← LinearMap.sub_apply,← map_sub]
  refine ((Matrix.toEuclideanLin (A - B)).toContinuousLinearMap.le_opNorm x).trans ?_
  rw [hx,mul_one]
  have hm := RoundedTaylor.entry_error (A-B) he h
  rw [Matrix.l2_opNorm_def] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right hcard he)

theorem entry_of_near {ε : ℝ} (h : Near U V ε) (i j : Bits n) :
    ‖entry n U i j - entry n V i j‖ ≤ ε :=
  (PiLp.norm_apply_le _ i).trans (h (EuclideanSpace.single j 1) (by simp))

def Close (A B : Numerators n) (t : ℕ) : Prop :=
  ∀ i j, |(A i j).1 - (B i j).1| ≤ (t:ℤ) ∧ |(A i j).2 - (B i j).2| ≤ (t:ℤ)

instance (A B : Numerators n) (t : ℕ) : Decidable (Close A B t) := by
  unfold Close
  infer_instance

theorem close_real {x y : ℝ} {a b : ℤ} {t : ℕ}
    (ha : AccurateReal x a p) (hb : AccurateReal y b p) (h : |a-b| ≤ (t:ℤ)) :
    |x-y| ≤ ((t:ℝ)+2) * r p := by
  have he : |(a:ℝ)-b| ≤ (t:ℝ) := by exact_mod_cast h
  rw [r,← div_eq_mul_inv,le_div_iff₀ (by positivity),← abs_of_pos (by positivity : (0:ℝ)<2^p),
    ← abs_mul,sub_mul]
  unfold AccurateReal at ha hb
  rw [abs_le] at ha hb he ⊢
  constructor <;> linarith

theorem compare {A B : Numerators n} {t : ℕ} (hn : n ≤ 3)
    (ha : Accurate U A p) (hb : Accurate V B p) (h : Close A B t) :
    Near U V (16 * ((t:ℝ)+2) * r p) := by
  rw [show 16 * ((t:ℝ)+2) * r p = 8 * (2 * (((t:ℝ)+2)*r p)) by ring]
  apply entry_near hn (by have := pos p; positivity)
  intro i j
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,two_mul]
  exact add_le_add (close_real (ha i j).1 (hb i j).1 (h i j).1)
    (close_real (ha i j).2 (hb i j).2 (h i j).2)

theorem match_real {x y : ℝ} {a b : ℤ} {t : ℕ}
    (ha : AccurateReal x a p) (hb : AccurateReal y b p) (h : |x-y| ≤ (t:ℝ) * r p) :
    |a-b| ≤ ((t+2:ℕ):ℤ) := by
  rw [r,← div_eq_mul_inv,le_div_iff₀ (by positivity),← abs_of_pos (by positivity : (0:ℝ)<2^p),
    ← abs_mul,sub_mul] at h
  unfold AccurateReal at ha hb
  have he : |(a:ℝ)-b| ≤ ((t+2:ℕ):ℝ) := by
    rw [abs_le] at ha hb h ⊢
    push_cast
    constructor <;> linarith
  exact_mod_cast he

theorem matches_grid {A B : Numerators n} {t : ℕ}
    (ha : Accurate U A p) (hb : Accurate V B p) (h : Near U V (t * r p)) :
    Close A B (t+2) := by
  intro i j
  have he := entry_of_near h i j
  exact ⟨match_real (ha i j).1 (hb i j).1
      ((Complex.abs_re_le_norm _).trans he),
    match_real (ha i j).2 (hb i j).2 ((Complex.abs_im_le_norm _).trans he)⟩

end FourierSchur.SKReadout

end
end

-- SK Candidates
section

/-! The next table is selected from a fixed number of word templates.
The algorithm never has to identify the spectral coordinates. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKCandidates
open Model Library SpecialLibrary SKScales SKDictionary
variable {n b k : ℕ} {G : Alphabet} {D : Table n}

def pairs (D : Table n) : Table n :=
  D.flatMap fun c => D.map fun d => circuitComm c d

def words (D : Table n) : ℕ → Table n
  | 0 => [[]]
  | j+1 => combine (pairs D) (words D j)

theorem mem_pairs {w : Circuit n} :
    w ∈ pairs D ↔ ∃ c ∈ D, ∃ d ∈ D, circuitComm c d = w := by
  simp only [pairs,List.mem_flatMap,List.mem_map]

theorem empty : SU (run ([] : Circuit n)) := LinearMap.det_id

theorem det_dagger {w : Circuit n} (hw : SU (run w)) : SU (run (dagger w)) := by
  rw [run_dagger]
  have h := LinearEquiv.det_mul_det_symm (run w).toLinearEquiv
  unfold SU at hw
  rw [hw,one_mul] at h
  exact h

theorem valid_pairs (hc : Closed G) (hd : Valid G D b) : Valid G (pairs D) (4*b) := by
  intro w hw
  obtain ⟨c,hc',d,hd',rfl⟩ := mem_pairs.mp hw
  obtain ⟨ca,cs,cl⟩ := hd c hc'
  obtain ⟨da,ds,dl⟩ := hd d hd'
  refine ⟨allowed_comm hc ca da,concat (concat (concat (det_dagger ds) (det_dagger cs)) ds) cs,?_⟩
  rw [SKTransfer.comm_length]
  omega

theorem valid_words (hc : Closed G) (hd : Valid G D b) (j : ℕ) :
    Valid G (words D j) (j*(4*b)) := by
  induction j with
  | zero =>
    intro c h
    simp [words] at h
    subst c
    exact ⟨fun _ h' => (List.not_mem_nil h').elim,empty,Nat.zero_le _⟩
  | succ j ih =>
    rw [words,Nat.succ_mul,Nat.add_comm]
    exact (valid_pairs hc hd).combine_tables ih

def discrepancy (δ : ℝ) : ℝ := 2 * (δ / 2^46) * (2 * (4*δ) + δ/2^46)

theorem pair_cover {δ : ℝ} (hp : 0 < δ)
    (hD : Covers D (4*δ) (δ/2^46)) (p : UnitaryOn n × UnitaryOn n)
    (hg : SKDecompose.Good δ p) :
    ∃ c ∈ pairs D, Near (run c) (SKDecompose.comm p) (discrepancy δ) := by
  obtain ⟨a,ha,ea⟩ := hD p.1 hg.1 hg.2.2.1
  obtain ⟨b,hb,eb⟩ := hD p.2 hg.2.1 hg.2.2.2
  refine ⟨circuitComm a b,mem_pairs.mpr ⟨a,ha,b,hb,rfl⟩,?_⟩
  rw [run_comm]
  exact SKStability.simultaneous p.1 p.2 (run a) (run b) (by positivity : 0 ≤ δ/2^46)
    (by positivity : 0 ≤ 4*δ) hg.2.2.1 hg.2.2.2 ea eb

theorem word_cover {δ : ℝ} (hp : 0 < δ)
    (hD : Covers D (4*δ) (δ/2^46)) (l : List (UnitaryOn n × UnitaryOn n))
    (hg : ∀ p ∈ l, SKDecompose.Good δ p) :
    ∃ c ∈ words D l.length, Near (run c) (SKDecompose.run l) (l.length * discrepancy δ) := by
  induction l with
  | nil => exact ⟨[],by simp [words],fun x _ => by simp [run,SKDecompose.run]⟩
  | cons p l ih =>
    obtain ⟨c,hc,ec⟩ := pair_cover hp hD p (hg p List.mem_cons_self)
    obtain ⟨d,hd,ed⟩ := ih (fun q hq => hg q (List.mem_cons_of_mem _ hq))
    rw [List.length_cons,words]
    refine ⟨c++d,mem_combine.mpr ⟨c,hc,d,hd,rfl⟩,?_⟩
    intro x hx
    rw [run_append,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact near_comp ec ed x hx

theorem cover (hn : n ≤ 3) (hk : 100 ≤ k)
    (hD : Covers D (4*r (k/2)) (r (k/2)/2^46)) :
    Covers (words D (2^n-1)) (r k) (r k/2^32) := by
  intro U hu he
  obtain ⟨l,hL,hg,hU⟩ := SKDecompose.decompose_exact_count U hu (pos (k/2))
    (small _) fun x hx => (he x hx).trans (halved k).1
  obtain ⟨c,hc,ec⟩ := word_cover (pos _) hD l hg
  rw [hL] at hc
  refine ⟨c,hc,fun x hx => ?_⟩
  have h8 : (↑(2^n-1 : ℕ) : ℝ) ≤ 8 := by
    exact_mod_cast (Nat.sub_le (2^n) 1).trans (Nat.pow_le_pow_right (by decide : 0<2) hn)
  have hl : (l.length:ℝ) ≤ 8 := by rwa [hL]
  have hp := pos (k/2)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (SKDecompose.run l x) _).trans ?_
  rw [norm_sub_rev (SKDecompose.run l x) (U x)]
  exact (add_le_add (ec x hx) (hU x hx)).trans ((add_le_add
    (mul_le_mul_of_nonneg_right hl (show 0 ≤ discrepancy (r (k/2)) by
      unfold discrepancy; positivity))
    (mul_le_mul_of_nonneg_right h8 (by positivity))).trans (accumulated hk))

end FourierSchur.SKCandidates

end
end

-- SK Schedule
section

/-! # Resource inequalities for three recursive table calls -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKSchedule
open Model Library SKDictionary

theorem shrink {k j : ℕ} (hk : 100 ≤ k) (hj : j ≤ k/2+30) :
    84 * (j+1)^25 ≤ (k+1)^25 := by
  have h : 6*(j+1) ≤ 5*(k+1) := by omega
  have h₁ := Nat.pow_le_pow_left h 25
  rw [Nat.mul_pow,Nat.mul_pow] at h₁
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 5^25)
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (show 5^25*84 ≤ 6^25 by decide)).trans h₁

def limit (b k : ℕ) := b * (k+1)^25

theorem grow (b : ℕ) {k : ℕ} (hk : 100 ≤ k) :
    84 * limit b (k/2+30) ≤ limit b k := by
  unfold limit
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left b (shrink hk le_rfl)

theorem monotone (b : ℕ) {k j : ℕ} (hj : j ≤ k) : limit b j ≤ limit b k :=
  Nat.mul_le_mul_left b (Nat.pow_le_pow_left (Nat.add_le_add_right hj 1) _)

theorem base (b k : ℕ) : b ≤ limit b k := Nat.le_mul_of_pos_right _ (by positivity)

theorem increase {G : Alphabet} {n b d : ℕ} {D : Table n} (hd : Valid G D b) (h : b ≤ d) :
    Valid G D d := by
  intro c hc
  obtain ⟨a,s,l⟩ := hd c hc
  exact ⟨a,s,l.trans h⟩

def visits : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j+1, k =>
    if k < 100 then 1 else
      visits j (k/2-2) + visits j (k/2+14) + visits j (k/2+30) + 1

theorem calls (j k : ℕ) : visits j k ≤ limit 1 k := by
  induction j generalizing k with
  | zero => exact base 1 _
  | succ j ih =>
    rw [visits]
    split_ifs with h
    · exact base 1 _
    have a := (ih (k/2-2)).trans (monotone 1 (by omega : k/2-2 ≤ k/2+30))
    have b := (ih (k/2+14)).trans (monotone 1 (by omega : k/2+14 ≤ k/2+30))
    have c := ih (k/2+30)
    have e := base 1 (k/2+30)
    exact le_trans (by omega) (grow 1 (Nat.le_of_not_gt h))

end FourierSchur.SKSchedule

end
end

-- SK Select
section

/-! # Integer decisions for table compression and target selection

A representative is determined by a fixed finite address around the
identity. An address is a matrix of pairs of bounded offsets. Only the
integer description of the circuit is inspected at run time.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKSelect
open Model Generation Library SpecialLibrary SKScales SKDictionary SKReadout

variable {n b p : ℕ} {G : Alphabet} {D : Table n}

def pick (ok : Circuit n → Bool) : Table n → Circuit n
  | [] => []
  | a :: l => if ok a then a else pick ok l

theorem picked {ok : Circuit n → Bool} {a : Circuit n} (ha : a ∈ D) (h : ok a) :
    pick ok D ∈ D ∧ ok (pick ok D) := by
  induction D with
  | nil => simp at ha
  | cons c l ih =>
    rw [pick]
    split_ifs with hc
    · exact ⟨List.mem_cons_self,hc⟩
    · have hm : a ∈ l := (List.mem_cons.mp ha).resolve_left (fun e => hc (e ▸ h))
      exact ⟨List.mem_cons_of_mem _ (ih hm).1,(ih hm).2⟩

theorem pick_ok (ok : Circuit n → Bool) (hd : Valid G D b) :
    Allowed G (pick ok D) ∧ SU (run (pick ok D)) ∧ (pick ok D).length ≤ b := by
  induction D with
  | nil => exact ⟨fun _ h => (List.not_mem_nil h).elim,LinearMap.det_id,Nat.zero_le _⟩
  | cons c l ih =>
    rw [pick]
    split_ifs
    · exact hd _ List.mem_cons_self
    · exact ih fun _ h => hd _ (List.mem_cons_of_mem _ h)

abbrev Read (n : ℕ) := Circuit n → ℕ → Numerators n
def Sound (G : Alphabet) (M : Read n) : Prop :=
  ∀ c, Allowed G c → ∀ q, Accurate (run c) (M c q) q

def search (M : Read n) (p t : ℕ) (A : Numerators n) (D : Table n) :=
  pick (fun c => decide (Close (M c p) A t)) D

theorem search_near {M : Read n} (hm : Sound G M) (hd : Valid G D b) (hn : n ≤ 3)
    {A : Numerators n} {t : ℕ} {U : UnitaryOn n} (ha : Accurate U A p)
    (h : ∃ c ∈ D, Near (run c) U (t * r p)) :
    Near (run (search M p (t+2) A D)) U (16 * ((t:ℝ)+4) * r p) := by
  obtain ⟨c,hc,ec⟩ := h
  let ok := fun d => decide (Close (M d p) A (t+2))
  have hok : ok c := decide_eq_true (matches_grid (hm c (hd c hc).1 p) ha ec)
  have hh := picked (ok := ok) hc hok
  have he := SKReadout.compare hn (hm _ (hd _ hh.1).1 p) ha
    (show Close (M (pick ok D) p) A (t+2) from of_decide_eq_true hh.2)
  rw [show (t:ℝ)+4 = ((t+2:ℕ):ℝ)+2 by push_cast; ring]
  exact he

abbrev Offset := Fin 17179869185
abbrev Address (n : ℕ) := Bits n → Bits n → Offset × Offset
def decode (a : Offset) : ℤ := a.val - (8589934592 : ℤ)

theorem represent (a : ℤ) (h : |a| ≤ 8589934592) : ∃ i : Offset, decode i = a := by
  rw [abs_le] at h
  exact ⟨⟨(a+8589934592).toNat, by omega⟩, by unfold decode; simp; omega⟩

def encode (B : Numerators n) (a : Address n) : Numerators n :=
  fun i j => ((B i j).1 + decode (a i j).1,(B i j).2 + decode (a i j).2)

theorem address {A B : Numerators n} (h : Close A B (2^32+2)) :
    ∃ a : Address n, encode B a = A := by
  have h₁ (i j : Bits n) : ∃ x : Offset, decode x = (A i j).1 - (B i j).1 :=
    represent _ ((h i j).1.trans (by norm_num))
  have h₂ (i j : Bits n) : ∃ x : Offset, decode x = (A i j).2 - (B i j).2 :=
    represent _ ((h i j).2.trans (by norm_num))
  choose X hX using h₁
  choose Y hY using h₂
  refine ⟨fun i j => (X i j,Y i j),?_⟩
  funext i j
  simp [encode,hX,hY]

def compress (M : Read n) (k : ℕ) (D : Table n) : Table n :=
  (Finset.univ : Finset (Address n)).toList.map
    fun a => search M (k+32) 3 (encode (M [] (k+32)) a) D

theorem length (M : Read n) (k : ℕ) (D : Table n) :
    (compress M k D).length = Fintype.card (Address n) := by
  rw [compress,List.length_map,Finset.length_toList,Finset.card_univ]

theorem valid (M : Read n) (k : ℕ) (hd : Valid G D b) : Valid G (compress M k D) b := by
  intro c hc
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hc
  exact pick_ok _ hd

end FourierSchur.SKSelect

end
end

-- SK Seed
section

/-! # A fixed initial dictionary consisting of special words over G -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKSeed
open Model Library SpecialLibrary SKDictionary DenseLibrary
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {G : Alphabet}

theorem comm_special (A B : UnitaryOn n) : SU (comm A B) := by
  have ha := LinearEquiv.det_mul_det_symm A.toLinearEquiv
  have hb := LinearEquiv.det_mul_det_symm B.toLinearEquiv
  change LinearMap.det (A.toLinearEquiv.toLinearMap.comp
    (B.toLinearEquiv.toLinearMap.comp (A.toLinearEquiv.symm.toLinearMap.comp
       B.toLinearEquiv.symm.toLinearMap))) = 1
  simp only [LinearMap.det_comp]
  rw [← mul_assoc _ _ (LinearMap.det B.toLinearEquiv.symm.toLinearMap),
    mul_comm (LinearMap.det B.toLinearEquiv.toLinearMap),mul_assoc _ _ (LinearMap.det B.toLinearEquiv.symm.toLinearMap),
    hb, mul_one, ha]

theorem special_word (hG : Universal G) (hC : Closed G) (hn : 1 ≤ n) (hn' : n ≤ 3)
    (U : UnitaryOn n) (hu : SU U) (δ : ℝ) (hδ : 0 < δ) :
    ∃ w : Circuit n, Allowed G w ∧ SU (run w) ∧ Near (run w) U δ := by
  obtain ⟨A,B,ha,hb,rfl⟩ := SKTransfer.special_factors U hu
  obtain ⟨c,hc,ec⟩ := hG n hn hn' A ha (δ/4) (by positivity)
  obtain ⟨d,hd,ed⟩ := hG n hn hn' B hb (δ/4) (by positivity)
  refine ⟨circuitComm c d,allowed_comm hC hc hd,?_⟩
  rw [run_comm]
  exact ⟨comm_special _ _,SKTransfer.comm_error ec ed⟩

theorem finite (hG : Universal G) (hC : Closed G) (hn : 1 ≤ n) (hn' : n ≤ 3)
    (δ : ℝ) (hδ : 0 < δ) : ∃ (s : Table n) (b : ℕ), Valid G s b ∧ ∀ U : UnitaryOn n, SU U → ∃ c ∈ s, Near (run c) U δ := by
  classical
  let _ := compact_unitaries (Bits n)
  let S : Set (GroupU (Bits n)) :=
    {A | LinearMap.det (gateEquiv n A).toLinearEquiv.toLinearMap = 1}
  have ht : TotallyBounded S := isCompact_univ.totallyBounded.subset (Set.subset_univ S)
  obtain ⟨t,hsub,hfin,hcover⟩ :=
    Metric.finite_approx_of_totallyBounded ht (δ / 2) (half_pos hδ)
  have hc : ∀ a : t, ∃ C : Circuit n, Allowed G C ∧ SU (run C) ∧
      ∀ x : Space n, ‖x‖ = 1 → ‖run C x - gateEquiv n a x‖ ≤ δ / 2 :=
    fun z => special_word hG hC hn hn' _ (hsub z.property) _ (half_pos hδ)
  choose C hC using hc
  let _ := hfin.fintype
  obtain ⟨b,hb⟩ := (Set.finite_range (fun z => (C z).length)).bddAbove
  refine ⟨Finset.univ.toList.map C,b,?_,?_⟩
  · intro c h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨(hC i).1,(hC i).2.1,hb ⟨i,rfl⟩⟩
  intro U hU
  obtain ⟨A,rfl⟩ := (gateEquiv n).surjective U
  have hm := hcover (show A ∈ S from hU)
  simp only [Set.mem_iUnion, Metric.mem_ball] at hm
  obtain ⟨B,hB,hAB⟩ := hm
  let y : t := ⟨B,hB⟩
  refine ⟨C y,List.mem_map.mpr ⟨y,by simp,rfl⟩,?_⟩
  intro x hx
  have hBA : dist B A ≤ δ / 2 := by rw [dist_comm]; exact hAB.le
  exact (norm_sub_le_norm_sub_add_norm_sub _ (gateEquiv n B x) _).trans
    ((add_le_add ((hC y).2.2 x hx) ((gate_error B A x hx).trans hBA)).trans_eq (add_halves δ))

end FourierSchur.SKSeed

end
end

-- SK Refine
section

/-! # Word selection by integer comparison at each scale -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKRefine
open Model Generation Library SpecialLibrary SKScales SKDictionary SKReadout SKSelect SKCandidates

variable {n b k : ℕ} {G : Alphabet} {D : Table n} {M : Read n}

theorem sound (hn : n ≤ 3) (num : ∀ g : Gate n, ℕ → Numerators g.active)
    (h : ∀ g : Gate n, g.U ∈ G g.active → ∀ q, Accurate g.U (num g q) q) :
    Sound G (SKEvaluate.eval num) := by
  intro c hc p
  exact SKEvaluate.accurate hn num c p fun g hg => h g (hc _ hg) _

theorem net (hm : Sound G M) (hd : Valid G D b) (hn : n ≤ 3)
    (hc : Covers D (r k) (r k / 2^32)) :
    Net (compress M k D) k := by
  intro U hu he
  obtain ⟨A,ha⟩ := accurate_exists U (k+32)
  have hid := hm [] (fun _ h => (List.not_mem_nil h).elim) (k+32)
  have hnear : Near U (run []) ((↑(2^32 : ℕ) : ℝ) * r (k+32)) := by
    rw [shift]
    push_cast
    intro x hx
    exact (he x hx).trans_eq (by ring)
  obtain ⟨a,hA⟩ := address (matches_grid ha hid hnear)
  let w := search M (k+32) 3 A D
  refine ⟨w, List.mem_map.mpr ⟨a, by simp, ?_⟩,?_⟩
  · rw [hA]
  · have hc' := hc U hu he
    rw [show r k / 2^32 = (↑(1 : ℕ) : ℝ) * r (k+32) by rw [shift]; norm_num] at hc'
    have hw := search_near hm hd hn ha hc'
    intro x hx
    refine (hw x hx).trans ?_
    rw [shift,Nat.cast_one]
    linarith [pos k]

def make (M : Read n) (k : ℕ) (D E F : Table n) :=
  compress M k (words (triple D E F) (2^n-1))

theorem refine_table (hm : Sound G M) (hc : Closed G) (hn : n ≤ 3) (hk : 100 ≤ k)
    {E F : Table n} (hd : Valid G D b) (he : Valid G E b) (hf : Valid G F b)
    (hD : Net D (k/2-2)) (hE : Net E (k/2+14)) (hF : Net F (k/2+30)) :
    Valid G (make M k D E F) (84*b) ∧ Net (make M k D E F) k := by
  have ha := hd.combine_tables (he.combine_tables hf)
  have hb := valid_words hc ha (2^n-1)
  refine ⟨?_,net hm hb hn (cover hn hk (triples (by omega) hd he hD hE hF))⟩
  intro c h
  obtain ⟨h1,h2,h3⟩ := valid M k hb c h
  refine ⟨h1,h2,h3.trans ?_⟩
  have hs : 2^n ≤ 8 := Nat.pow_le_pow_right (by decide) hn
  exact (Nat.mul_le_mul_right _ (show 2^n-1 ≤ 7 by omega)).trans (by omega)

end FourierSchur.SKRefine

end
end

-- SK Build
section

/-! # Recursive construction of the full sequence of local tables -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKBuild
open Model Generation Library SpecialLibrary SKScales SKDictionary SKReadout SKSelect SKRefine SKSchedule
variable {n b k : ℕ} {G : Alphabet} {D : Table n} {M : Read n}

def Seed (G : Alphabet) (D : Table n) (b : ℕ) : Prop :=
  Valid G D b ∧ ∀ U : UnitaryOn n, SU U → ∃ c ∈ D, Near (run c) U (r 120)

theorem start (hu : Universal G) (hc : Closed G) (h : 1 ≤ n) (hn : n ≤ 3) :
    ∃ (D : Table n) (b : ℕ), Seed G D b :=
  SKSeed.finite hu hc h hn _ (pos 120)

theorem seed_net (hd : Seed G D b) (hk : k < 100) : Net D k := by
  intro U hU _
  obtain ⟨c,hc,ec⟩ := hd.2 U hU
  rw [← shift]
  exact ⟨c,hc,fun x hx => (ec x hx).trans (anti (by omega))⟩

def build (M : Read n) (D : Table n) : ℕ → ℕ → Table n
  | 0, _ => D
  | j+1, k =>
    if k < 100 then D else
      make M k (build M D j (k/2-2)) (build M D j (k/2+14)) (build M D j (k/2+30))

theorem size (M : Read n) (D : Table n) (j k : ℕ) :
    (build M D j k).length ≤ D.length + Fintype.card (Address n) := by
  cases j with
  | zero => exact Nat.le_add_right _ _
  | succ j =>
    rw [build]
    split_ifs
    · exact Nat.le_add_right _ _
    · rw [make,SKSelect.length]
      exact Nat.le_add_left _ _

theorem correct (hm : Sound G M) (hc : Closed G) (hn : n ≤ 3) (hd : Seed G D b)
    (j k : ℕ) (hj : k ≤ j) :
    Valid G (build M D j k) (limit b k) ∧ Net (build M D j k) k := by
  induction j generalizing k with
  | zero =>
    rw [build]
    exact ⟨increase hd.1 (base b _),seed_net hd (by omega)⟩
  | succ j ih =>
    rw [build]
    split_ifs with hk
    · exact ⟨increase hd.1 (base b _),seed_net hd hk⟩
    have h : 100 ≤ k := by omega
    obtain ⟨a,ha⟩ := ih (k/2-2) (by omega)
    obtain ⟨c,hc'⟩ := ih (k/2+14) (by omega)
    obtain ⟨d,hf⟩ := ih (k/2+30) (by omega)
    have ht := refine_table hm hc hn h
      (increase a (monotone b (by omega : k/2-2 ≤ k/2+30)))
      (increase c (monotone b (by omega : k/2+14 ≤ k/2+30))) d ha hc' hf
    exact ⟨increase ht.1 (grow b h),ht.2⟩

end FourierSchur.SKBuild

end
end

-- SK Program
section

/-! # A finite-precision search for a word approximating a prescribed target -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKProgram
open Model Generation Library SpecialLibrary SKScales SKDictionary SKReadout SKSelect SKSchedule SKBuild
variable {n b k : ℕ} {G : Alphabet} {D : Table n} {M : Read n} {U : UnitaryOn n}

def lookup (M : Read n) (A : ℕ → Numerators n) (k : ℕ) (D : Table n) : Circuit n :=
  search M (k+32) (65536+2) (A (k+32)) D

theorem choose (hm : Sound G M) (hn : n ≤ 3) (A : ℕ → Numerators n)
    (ha : ∀ p, Accurate U (A p) p) (hd : Valid G D b)
    (h : ∃ c ∈ D, Near (run c) U (r k / 2^16)) :
    let c := lookup M A k D
    Allowed G c ∧ SU (run c) ∧ c.length ≤ b ∧ Near (run c) U (r (k+1)) := by
  have hw := pick_ok (fun c => decide (Close (M c (k+32)) (A (k+32)) (65536+2))) hd
  refine ⟨hw.1,hw.2.1,hw.2.2,?_⟩
  rw [show r k / 2^16 = (↑(65536:ℕ) : ℝ) * r (k+32) by rw [shift]; push_cast; ring] at h
  have hs := search_near hm hd hn (ha _) h
  intro x hx
  refine (hs x hx).trans ?_
  rw [shift,shift]
  push_cast
  linarith [pos k]

def program (M : Read n) (D : Table n) (A : ℕ → Numerators n) : ℕ → Circuit n
  | 0 => lookup M A 0 D
  | k+1 =>
      let c := program M D A k
      lookup M A (k+1) (combine [c] (build M D (k+1) (k+1)))

theorem stages (hm : Sound G M) (hc : Closed G) (hn : n ≤ 3) (hd : Seed G D b)
    (A : ℕ → Numerators n) (hu : SU U) (ha : ∀ p, Accurate U (A p) p) (k : ℕ) :
    let c := program M D A k
    Allowed G c ∧ SU (run c) ∧ c.length ≤ (k+1) * limit b k ∧
      Near (run c) U (r (k+1)) := by
  induction k with
  | zero =>
    rw [program]
    apply choose hm hn A ha (increase hd.1 (by rw [Nat.zero_add,Nat.one_mul]; exact base _ _))
    obtain ⟨c,hc',ec⟩ := hd.2 U hu
    rw [← shift]
    exact ⟨c,hc',fun x hx => (ec x hx).trans (anti (by decide))⟩
  | succ k ih =>
    let c := program M D A k
    obtain ⟨a,s,l,e⟩ := ih
    have h₁ : Valid G [c] ((k+1)*limit b (k+1)) := by
      intro w hw
      rw [List.mem_singleton] at hw
      subst w
      exact ⟨a,s,l.trans (Nat.mul_le_mul_left _ (monotone b (Nat.le_succ _)))⟩
    obtain ⟨hv,ht⟩ := correct hm hc hn hd (k+1) (k+1) le_rfl
    have h₂ := h₁.combine_tables hv
    rw [← Nat.succ_mul] at h₂
    rw [program]
    apply choose hm hn A ha h₂
    obtain ⟨w,hw,ew⟩ := ht _ (residual hu s) (SKStepCore.residual_error e)
    exact ⟨c++w,mem_combine.mpr ⟨c,List.mem_singleton_self _,w,hw,rfl⟩,complete ew⟩

theorem inverse_precision (N : ℕ) : r (Nat.log 2 N+1) ≤ 1 / (N+1:ℝ) := by
  rw [r,← one_div]
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_of_lt h)

end FourierSchur.SKProgram

end
end
