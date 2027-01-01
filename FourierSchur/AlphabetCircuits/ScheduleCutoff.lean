import FourierSchur.MatrixMultiplication.RationalRank
import FourierSchur.RowOperations.RowCutBound
import FourierSchur.CircuitPrimitives.SmallUniformBlockAddress
import FourierSchur.Interactions.PriceChecked
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.RowOperations.RowHalvingPaidAssembly
import FourierSchur.PulseGeneration.Flag
import FourierSchur.CircuitPrimitives.SmallUniformPathUpdate
import FourierSchur.CircuitPrimitives.PulseCompactPhysical
import Mathlib.MeasureTheory.Function.Floor

-- Original Alphabet Schedule Cutoff
section

/-! # Polynomial evaluator for the normalized H.3 pulse envelope

An antiderivative of the unclipped polynomial suffices between -1 and
zero. Clipping the argument before evaluating the polynomial is exact,
and the global derivative bound controls its use at a dyadic argument. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Cutoff
open GridCutoff Finset Set

def summand (n k : ℕ) (x : ℝ) :=
  ((-1:ℝ)^k*(n.choose k:ℝ)) * (1+2*x)^(2*k+1) / (2*((2*k+1:ℕ):ℝ))

def primitive (n : ℕ) (x : ℝ) := ∑ k ∈ range (n+1), summand n k x

theorem summand_deriv (n k : ℕ) (x : ℝ) :
    HasDerivAt (summand n k) ((-((1+2*x)^2))^k * (n.choose k:ℝ)) x := by
  have hd : HasDerivAt (fun y : ℝ => 1+2*y) 2 x := by
    simpa using (((hasDerivAt_id' x).const_mul 2).const_add 1)
  have he := (((hd.pow (2*k+1)).const_mul ((-1:ℝ)^k*(n.choose k:ℝ))).div_const
    (2*((2*k+1:ℕ):ℝ)))
  have hz : ((-1:ℝ)^k*(n.choose k:ℝ)) *
      (((2*k+1:ℕ):ℝ)*(1+2*x)^(2*k+1-1)*2) / (2*((2*k+1:ℕ):ℝ)) =
      (-((1+2*x)^2))^k * (n.choose k:ℝ) := by
    rw [Nat.add_sub_cancel,show -((1+2*x)^2) = (-1)*(1+2*x)^2 by ring,mul_pow,← pow_mul]
    field_simp
  rw [← hz]
  exact he

theorem primitive_deriv (L : ℕ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 0) :
    HasDerivAt (primitive (degree L)) (density L x) x := by
  have hp : 0 ≤ 1-(1+2*x)^2 := by nlinarith [hx.1,hx.2]
  rw [form,max_eq_right hp,sub_eq_neg_add,add_pow]
  simp only [one_pow,mul_one]
  exact HasDerivAt.fun_sum (fun k _ => summand_deriv (degree L) k x)

theorem integrated (L : ℕ) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 0) :
    (∫ x in (-1:ℝ)..t, density L x) = primitive (degree L) t - primitive (degree L) (-1) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ((density_cont L).intervalIntegrable _ _)
  intro x hx
  rw [uIcc_of_le ht.1] at hx
  exact primitive_deriv L ⟨hx.1,hx.2.trans ht.2⟩

theorem formula (L : ℕ) (x : ℝ) :
    g L x = (primitive (degree L) 0 - primitive (degree L) (-1))⁻¹ *
      (primitive (degree L) (min (max (-1) x) 0) - primitive (degree L) (-1)) := by
  have h : g L x = g L (min (max (-1) x) 0) := by
    rcases le_total x (-1) with he|he
    · rw [max_eq_left he,min_eq_left (by norm_num : (-1:ℝ) ≤ 0),left L he,left L le_rfl]
    rw [max_eq_right he]
    rcases le_total x 0 with he|he
    · rw [min_eq_left he]
    rw [min_eq_right he,right L he,right L le_rfl]
  have h₀ : (0:ℝ) ∈ Icc (-1:ℝ) 0 := ⟨by norm_num,le_rfl⟩
  have hx : min (max (-1:ℝ) x) 0 ∈ Icc (-1:ℝ) 0 :=
    ⟨le_min (le_max_left _ _) h₀.1, min_le_right _ _⟩
  rw [h,g,mass,integrated L h₀,integrated L hx]

theorem lipschitz {L : ℕ} (hL : 1 ≤ L) (x y : ℝ) :
    |g L x - g L y| ≤ (10*(L:ℝ))*|x-y| := by
  have h (t : ℝ) : ‖deriv (g L) t‖ ≤ 10*(L:ℝ) := by
    rw [(g_deriv L t).deriv,norm_mul]
    have hd : ‖density L t‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (density_nonneg L t),form]
      exact pow_le_one₀ (le_max_left _ _) (max_le zero_le_one (sub_le_self _ (sq_nonneg _)))
    exact (mul_le_of_le_one_right (norm_nonneg _) hd).trans (norm_reciprocal hL)
  exact (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (g_deriv L t).differentiableAt) (fun t _ => h t) (mem_univ y) (mem_univ x)

end FourierSchur.OriginalAlphabet.PulseAddress.Cutoff

end
end

-- Original Alphabet Schedule Cutoff TM
section

/-! # A uniform polynomial-time machine for the normalized envelope

The degree is computed from the scale L. There is no advice containing
the normalizing integral or the coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Cutoff
open GridCutoff EffectiveLibraryBits A2TM SmallEraseTM
variable {α : Type} [Data α] {n k L : α → ℕ} {x : α → ℝ}

theorem exact_summand (hn : Small n) (hk : Small k) (hx : Exact x) :
    Exact (fun i => summand (n i) (k i) (x i)) := by
  have ht := ((Small.const 2).mul hk).add (Small.const 1)
  exact ((((Exact.one.neg.pow hk).mul (hn.choose hk)).mul
    ((Exact.one.add (Exact.two.mul hx)).pow ht))).div (Exact.two.mul ht.exact)

theorem exact_primitive (hn : Small n) (hx : Exact x) :
    Exact (fun i => primitive (n i) (x i)) := by
  let h := fast_id (α:=α × Ix)
  exact Exact.sum (hn.add (Small.const 1)) (fun i j => summand (n i) j (x i))
    (exact_summand (hn.comp h.fst) (Small.of_fast h.snd) (hx.comp h.fst))

theorem exact_clip (hx : Exact x) : Exact (fun i => min (max (-1) (x i)) 0) := by
  have hm : Exact (fun i => max (-1) (x i)) := by
    simp only [max_def]
    exact Exact.branch (Exact.one.neg.le hx) hx Exact.one.neg
  simp only [min_def]
  exact Exact.branch (hm.le Exact.zero) hm Exact.zero

theorem exact_g (hL : Small L) (hp : ∀ i, 1 ≤ L i) (hx : Exact x) :
    Exact (fun i => g (L i) (x i)) := by
  have hd : Small (fun i => degree (L i)) := by
    have he : (fun i => degree (L i)) = fun i => 5*L i := by
      funext i
      exact max_eq_right (by have := hp i; omega : 1 ≤ 5*L i)
    rw [he]
    exact (Small.const 5).mul hL
  simp only [formula]
  have h₁ := exact_primitive hd Exact.one.neg
  exact (((exact_primitive hd Exact.zero).sub h₁).inv).mul
    ((exact_primitive hd (exact_clip hx)).sub h₁)

theorem error_scale (m p : ℕ) : (m:ℝ)*err (p+m) ≤ err p := by
  rw [err,err,pow_add,mul_inv,← mul_assoc, mul_comm (m:ℝ),mul_assoc]
  have h : (m:ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n:=m)).le
  exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv]; exact div_le_one_of_le₀ h (by positivity))

theorem printable_g (hL : Small L) (hp : ∀ i, 1 ≤ L i) (hx : Printable x) :
    Printable (fun i => g (L i) (x i)) := by
  intro p h
  obtain ⟨y,hy,he⟩ := hx (h.add ((Small.const 10).mul hL))
  refine ⟨_,exact_g hL hp hy,fun i => ?_⟩
  refine (lipschitz (hp i) (y i) (x i)).trans ?_
  refine (mul_le_mul_of_nonneg_left (he i) (by positivity : (0:ℝ) ≤ 10*L i)).trans ?_
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using error_scale (10*L i) (p i)

end FourierSchur.OriginalAlphabet.PulseAddress.Cutoff

end
end

-- Original Alphabet Schedule Index
section

/-! # Addressing the two levels of the actual G.1 sequence -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress
open PaddedPhysical
open FourierSchur.Pulse
variable {α ι : Type} {n i r : ℕ}

theorem row_size (D : ℕ → List α) (hD : ∀ x, (D x).length = r) (n : ℕ) :
    ((List.range n).flatMap D).length = n*r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,
      List.length_append,ih,hD,Nat.succ_mul]

theorem row_at (D : ℕ → List α) (hD : ∀ x, (D x).length = r) (hi : i < n*r) :
    ((List.range n).flatMap D)[i]? = (D (i/r))[i%r]? := by
  induction n with
  | zero => simp at hi
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [Nat.succ_mul] at hi
    by_cases h : i < n*r
    · rw [List.getElem?_append_left (by rw [row_size D hD]; exact h)]
      exact ih h
    have hq : i/r = n := Nat.div_eq_of_lt_le (Nat.le_of_not_gt h) (by rw [Nat.succ_mul]; exact hi)
    have hm : i%r = i-n*r := by
      rw [Nat.mod_eq_sub_mul_div,hq,Nat.mul_comm r n]
    rw [List.getElem?_append_right (by rw [row_size D hD]; omega),row_size D hD,hq,hm]

def neg (t : ι × ℝ) := (t.1,-t.2)

theorem reversed_size (w : Word ι) : (reverseWord w).length = w.length := by
  simp [reverseWord]

theorem reversed_at (w : Word ι) (hi : i < w.length) :
    (reverseWord w)[i]? = (w[w.length-1-i]?).map neg := by
  have h : i < w.reverse.length := by simpa
  rw [reverseWord,List.getElem?_map,List.getElem?_eq_getElem h,List.getElem_reverse,
    List.getElem?_eq_getElem (by omega : w.length-1-i < w.length)]
  rfl

theorem reverse_append (u v : Word ι) :
    reverseWord (u ++ v) = reverseWord v ++ reverseWord u := by
  simp [reverseWord]

theorem reverse_twice (u : Word ι) : reverseWord (reverseWord u) = u := by
  simp [reverseWord,List.map_reverse,Function.comp_def]

theorem backwards_at (j : ι) (w : Word ι) (hi : i < w.length) :
    some (backwards j w i) = w[w.length-1-i]? := by
  induction w with
  | nil => simp at hi
  | cons a t ih =>
    rw [backwards,List.length_cons]
    split
    · rename_i h
      rw [ih h,show t.length+1-1-i = (t.length-1-i)+1 by omega,List.getElem?_cons_succ]
    · rename_i h
      rw [show t.length+1-1-i = 0 by omega,List.getElem?_cons_zero]

theorem physical_at (j : ι) (w : Word ι) (hi : i < w.length) :
    some (backwards j (reverseWord w) i) = (w[i]?).map neg := by
  rw [backwards_at _ _ (by rwa [reversed_size]),reversed_size,
    reversed_at _ (by omega),show w.length-1-(w.length-1-i) = i by omega]

end FourierSchur.OriginalAlphabet.PulseAddress

end
end

-- Original Alphabet Schedule Marks
section

/-! # Decoding the 128 quartic commutators without arithmetic on real amplitudes

The first flag selects the shaped pulse. The second flag negates the
duration. Neither the operator label nor these two flags depend on the
grid index, the state or the retained time. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress
open PaddedPhysical HaarDynamics
open FourierSchur.Pulse
variable {ι : Type}

abbrev Mark (ι : Type) := ι × Bool × Bool

def opposite (x : Mark ι) : Mark ι := (x.1,x.2.1,!x.2.2)
def reverse (v : List (Mark ι)) := v.reverse.map opposite
def value (c : ℝ) (b a : Bool) : ℝ :=
  if a then -(if b then c else 1) else (if b then c else 1)

def render (c w : ℝ) (x : Mark ι) := (x.1,value c x.2.1 x.2.2 * w)

noncomputable def stamp : Pulse.Tree ι → Bool → Bool → List (Mark ι)
  | .letter i,b,a => [(i,b,a)]
  | .fork p q,b,a =>
      let u := stamp p b a
      let v := stamp q false false
      u ++ v ++ reverse u ++ reverse v

theorem render_reverse (v : List (Mark ι)) (c w : ℝ) :
    (reverse v).map (render c w) = reverseWord (v.map (render c w)) := by
  rw [reverse,reverseWord,List.map_map,← List.map_reverse,List.map_map]
  apply List.map_congr_left
  rintro ⟨i,b,a⟩ _
  cases a <;> simp [Function.comp,render,value,opposite]

theorem render_tree (p : Pulse.Tree ι) (b a : Bool) (c w : ℝ) :
    (stamp p b a).map (render c w) = compile p (value c b a) w := by
  induction p generalizing b a with
  | letter i => rfl
  | fork p q hp hq =>
    simp only [stamp,compile,List.map_append,render_reverse,hp,hq]
    rfl

def marksOf (t : Terms) : List (Mark PulseChoice) :=
  t.flatMap (fun z => stamp z.2 true (decide (z.1 < 0)))

def marks := marksOf rawTerms

def shape (invert : Bool) (x g : ℝ) :=
  x*g*(if invert then -(64:ℝ)⁻¹ else (64:ℝ)⁻¹)

theorem signed (z c : ℝ) (hz : |z| = 1) : value c true (decide (z < 0)) = c*z := by
  rcases eq_or_eq_neg_of_abs_eq (hz.trans (abs_one.symm)) with rfl|rfl <;> norm_num [value]

theorem render_all (t : Terms) (h : ∀ z ∈ t, |z.1| = 1) (g : ℝ → ℝ)
    (v : Bool) (a θ x w : ℝ) :
    bracketSeed g (PaddedPhysical.weight (if v then -(64:ℝ)⁻¹ else (64:ℝ)⁻¹) t) a θ x w =
      (marksOf t).map (render (shape v x (g a)) w) := by
  induction t with
  | nil => rfl
  | cons z t ih =>
    have hz := h z List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [bracketSeed,PaddedPhysical.weight,List.map_cons,List.flatMap_cons,marksOf,
      List.map_append,render_tree,signed _ _ hz,shape,mul_assoc] at ht ⊢
    rw [ht]

theorem render_seed (g : ℝ → ℝ) (v : Bool) (a θ x w : ℝ) :
    bracketSeed g (terms v) a θ x w = marks.map (render (shape v x (g a)) w) :=
  render_all rawTerms (fun z hz => ((encode_raw (fun _ => (0:ℂ))).form z hz).2) g v a θ x w

end FourierSchur.OriginalAlphabet.PulseAddress

end
end

-- Original Alphabet Schedule Grid
section

/-! # Exact grid addresses and their pulse values

The ratio at every other Chebyshev vertex is inverted. This exchanges
the two endpoints, reverses the second grid, and negates its times.
The outer algorithm later reverses the complete list once more. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress
open PaddedPhysical HaarDynamics GridSymbol
open FourierSchur.Pulse
variable {ι : Type} {i J n : ℕ}

def reverseIndex (n i : ℕ) := if i < n then i else n-1-(i-n)
def endpoint (first : Bool) (n i : ℕ) := if i < n then first else !first
def returning (n i : ℕ) := decide (n ≤ i)
def reflect (r : Bool) (x : ι × ℝ) := if r then neg x else x

theorem paired (G : Bool → Word ι) (hG : ∀ e, (G e).length = n) (first : Bool)
    (hi : i < n+n) :
    (G first ++ reverseWord (G (!first)))[i]? =
    ((G (endpoint first n i))[reverseIndex n i]?).map (reflect (returning n i)) := by
  by_cases h : i < n
  · rw [List.getElem?_append_left (by rw [hG]; exact h),endpoint,if_pos h,
      reverseIndex,if_pos h]
    have ht : returning n i = false := by simp [returning,Nat.not_le_of_lt h]
    rw [ht]
    cases (G first)[i]? <;> rfl
  · have hn : n ≤ i := by omega
    rw [List.getElem?_append_right (by rw [hG]; exact hn),hG,reversed_at _ (by rw [hG]; omega),
      hG,endpoint,if_neg h,reverseIndex,if_neg h,returning,decide_eq_true hn]
    rfl

theorem reflected_lt (hi : i < n+n) : reverseIndex n i < n := by
  unfold reverseIndex
  split <;> omega

def zeta (L : ℕ) := ((L:ℝ)^(gridExponent 1))⁻¹
def iterations (L : ℕ) := 2*(L^2 * L^(gridExponent 1))^5

theorem iterations_eq (L : ℕ) : steps L 4 (zeta L) = iterations L := by
  unfold steps zeta iterations
  rw [div_inv_eq_mul]
  exact (congrArg (fun z : ℝ => ⌈z⌉₊) (by push_cast; rfl :
    2*((L:ℝ)^2 * (L:ℝ)^(gridExponent 1))^(4+1) =
      ((2*(L^2 * L^(gridExponent 1))^5 : ℕ):ℝ))).trans (Nat.ceil_natCast _)

def seed (L : ℕ) (v : Bool) := bracketSeed (GridCutoff.g L) (terms v)
def size (J : ℕ) := J*marks.length
def block (J : ℕ) := size J + size J

def arg (e : Bool) (m : ℕ) (w : ℝ) := max (-1) ((if e then 1 else 0) -
  (m+1:ℝ)*w^4*(1+w))

def seeds (L : ℕ) (v e : Bool) (w : ℝ) (m : ℕ) : Word PulseChoice :=
  seed L v (arg e m w) 0 (1+w) w

def segment (L J : ℕ) (v : Bool) (w : ℝ) (e : Bool) : Word PulseChoice :=
  gridWord (seed L v) J 4 0 (if e then 1 else 0) w

theorem segment_eq (L J : ℕ) (v : Bool) (w : ℝ) (e : Bool) :
    segment L J v w e = (List.range J).flatMap (seeds L v e w) := by
  simp only [segment,gridWord,add_zero,div_one,zero_mul,mul_zero,sub_zero]
  rfl

theorem seeds_eq (L : ℕ) (v e : Bool) (w : ℝ) (m : ℕ) :
    seeds L v e w m = marks.map (render (shape v (1+w) (GridCutoff.g L (arg e m w))) w) :=
  render_seed (GridCutoff.g L) v (arg e m w) 0 (1+w) w

theorem seeds_len (L : ℕ) (v e : Bool) (w : ℝ) (m : ℕ) :
    (seeds L v e w m).length = marks.length := by rw [seeds_eq,List.length_map]

theorem segment_len (L J : ℕ) (v : Bool) (w : ℝ) (e : Bool) :
    (segment L J v w e).length = size J := by
  rw [segment_eq,row_size _ (seeds_len L v e w)]
  rfl

theorem segment_at (L : ℕ) (v : Bool) (w : ℝ) (e : Bool) (hi : i < size J) :
    (segment L J v w e)[i]? =
    (marks[i%marks.length]?).map
      (render (shape v (1+w) (GridCutoff.g L (arg e (i/marks.length) w))) w) := by
  rw [segment_eq,row_at _ (seeds_len L v e w) hi,seeds_eq,List.getElem?_map]

end FourierSchur.OriginalAlphabet.PulseAddress

end
end

-- Original Alphabet Schedule Decode
section

/-! # A binary descriptor for every actual pulse in the scheduled evolution -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress
open PaddedPhysical HaarDynamics GridSymbol
open FourierSchur.Pulse
variable {L i n : ℕ}

def vertex (L j : ℕ) := scale L (j+1) (zeta L)
def startsAtOne (j : ℕ) := !(decide ((j+1)%2 = 0))
def roundWord (L : ℕ) (v : Bool) (j : ℕ) :=
  let G := segment L (iterations L) v (vertex L j)
  G (startsAtOne j) ++ reverseWord (G (!startsAtOne j))

theorem expansion (L : ℕ) (dual : Bool) (y : ℝ) :
    schedule L dual y =
      ((List.range (2*L-1)).flatMap (roundWord L (invert dual y))).reverse := by
  change (pulseWord (seed L (invert dual y)) L 4 0 (zeta L)).reverse = _
  rw [pulseWord,iterations_eq]
  apply congrArg List.reverse
  apply congrArg (fun f => (List.range (2*L-1)).flatMap f)
  funext j
  dsimp only
  by_cases h : (j+1)%2 = 0
  · rw [if_pos h,ratioWord,reverse_append,reverse_twice]
    simp only [roundWord,startsAtOne,decide_eq_true h,Bool.not_true,Bool.not_false]
    rfl
  · rw [if_neg h,ratioWord]
    simp only [roundWord,startsAtOne,decide_eq_false h,Bool.not_false,Bool.not_true]
    rfl

def total (L : ℕ) := (2*L-1)*block (iterations L)
theorem round_len (L : ℕ) (v : Bool) (j : ℕ) :
    (roundWord L v j).length = block (iterations L) := by
  rw [roundWord,List.length_append,reversed_size,segment_len,segment_len]
  rfl

theorem count (L : ℕ) (dual : Bool) (y : ℝ) :
    (schedule L dual y).length = total L := by
  rw [expansion,List.length_reverse,row_size _ (round_len L (invert dual y))]
  rfl

abbrev Code := ℕ × ℕ × Bool × Bool × Mark PulseChoice

def readMark (t : List (Mark PulseChoice)) (i : ℕ) :=
  (t[i]?).getD (HaarTail.firstChoice,false,false)

def item (J j i : ℕ) : Code :=
  let r := reverseIndex (size J) i
  (j,r/marks.length,endpoint (startsAtOne j) (size J) i,returning (size J) i,
    readMark marks (r%marks.length))

def decode (L i : ℕ) : Code :=
  let z := total L-1-i
  let J := iterations L
  item J (z/block J) (z%block J)

def evaluate (L : ℕ) (v : Bool) (x : Code) : PulseChoice × ℝ :=
  let w := vertex L x.1
  let c := shape v (1+w) (GridCutoff.g L (arg x.2.2.1 x.2.1 w))
  reflect x.2.2.2.1 (render c w x.2.2.2.2)

theorem right_pos {a b h : ℕ} (hi : h < a*b) : 0 < b :=
  by
    by_contra hb
    have hz : b = 0 := by omega
    simp [hz] at hi

theorem sample (t : List (Mark PulseChoice)) (n : ℕ) (hn : n < t.length)
    (w c : ℝ) (r : Bool) :
    ((t[n]?).map (render c w)).map (reflect r) =
      some (reflect r (render c w (readMark t n))) := by
  rw [readMark,List.getElem?_eq_getElem hn]
  rfl

theorem sample_value (t : List (Mark PulseChoice)) (n : ℕ) (hn : n < t.length)
    (L j m : ℕ) (v e r : Bool) :
    ((t[n]?).map (render (shape v (1+vertex L j) (GridCutoff.g L (arg e m (vertex L j))))
      (vertex L j))).map (reflect r) =
      some (evaluate L v (j,m,e,r,readMark t n)) :=
  sample _ _ hn _ _ _

theorem round_at (L j : ℕ) (v : Bool) (hi : i < block (iterations L)) :
    (roundWord L v j)[i]? = some (evaluate L v (item (iterations L) j i)) := by
  let n := size (iterations L)
  have ht : reverseIndex n i < n := reflected_lt hi
  have hm := right_pos (a:=iterations L) (b:=marks.length) ht
  have hr := Nat.mod_lt (reverseIndex n i) hm
  unfold roundWord
  rw [paired _ (segment_len _ _ _ _) _ hi,segment_at _ _ _ _ ht]
  exact sample_value marks _ hr L j (reverseIndex n i / marks.length) v
    (endpoint (startsAtOne j) n i) (returning n i)

theorem schedule_at (dual : Bool) (y : ℝ) (hi : i < total L) :
    (schedule L dual y)[i]? = some (evaluate L (invert dual y) (decode L i)) := by
  let P := (List.range (2*L-1)).flatMap (roundWord L (invert dual y))
  have hp : P.length = total L := row_size _ (round_len L (invert dual y)) _
  have hr : i < P.reverse.length := by rw [List.length_reverse,hp]; exact hi
  have hz : total L-1-i < total L := by omega
  have hb := right_pos (a:=2*L-1) (b:=block (iterations L)) hi
  have hr' : P.reverse[i]? = P[P.length-1-i]? := by
    rw [List.getElem?_eq_getElem hr,List.getElem_reverse,
      List.getElem?_eq_getElem (by omega : P.length-1-i < P.length)]
  rw [expansion,hr',hp]
  unfold P
  rw [row_at _ (round_len L (invert dual y)) hz]
  exact round_at _ _ _ (Nat.mod_lt _ hb)

end FourierSchur.OriginalAlphabet.PulseAddress

end
end

-- Digital Pulse Edge TM Shift
section

/-! # Turing printers for signed half-cell shifts in the physical grid transform -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model

open Computability Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open A2TM BinaryQFT SmallEraseTM
open TMPlaceCore (cat fast_unsigned)
open Polynomial (X eval_X)
open scoped Classical Real
variable {α : Type} [Data α] {n d p j i : α → ℕ}

def lineAngle (m : ℕ) (x : Bits 1) := -(Real.pi / 2^m) * (x 0).toNat
def highAngle (m : ℕ) (x : Bits 1) := Real.pi * (x 0).toNat - Real.pi / 2^(m+3)

theorem dyadic_pi (hn : Small n) :
    Printable (fun i => Real.pi / 2^(n i)) :=
  @Printable.divide α _ _ _ (@printable_pi α _)
    (Exact.two.pow hn) (fun _ => one_le_pow₀ (by norm_num))

theorem dyadic_pi_upper (m : ℕ) : Real.pi / 2^m ≤ 4 :=
  (div_le_self Real.pi_pos.le (one_le_pow₀ (by norm_num))).trans Real.pi_le_four

theorem line_printable (hn : Small n) (x : Bits 1) :
    Printable (fun i => lineAngle (n i) x) := by
  cases h : x 0
  · simp only [lineAngle,h,Bool.toNat_false,Nat.cast_zero,mul_zero]
    exact @printable_exact α _ _ Exact.zero
  · simp only [lineAngle,h,Bool.toNat_true,Nat.cast_one,mul_one]
    exact @Printable.neg α _ _ (dyadic_pi hn)

theorem high_printable (hn : Small n) (x : Bits 1) :
    Printable (fun i => highAngle (n i) x) := by
  have ha := @dyadic_pi α _ _ (hn.add (Small.const 3))
  cases h : x 0
  · simp only [highAngle,h,Bool.toNat_false,Nat.cast_zero,mul_zero]
    exact @Printable.sub α _ _ _ (@printable_exact α _ _ Exact.zero) ha
  · simp only [highAngle,h,Bool.toNat_true,Nat.cast_one,mul_one]
    exact @Printable.sub α _ _ _ (@printable_pi α _) ha

theorem line_bound (m : ℕ) (x : Bits 1) : |lineAngle m x| ≤ 4 := by
  cases h : x 0
  · simp [lineAngle,h]
  · simpa [lineAngle,h,abs_of_pos (by positivity : 0 < Real.pi / 2^m)]
      using dyadic_pi_upper m

theorem high_bound (m : ℕ) (x : Bits 1) : |highAngle m x| ≤ 4 := by
  have H := dyadic_pi_upper (m+3)
  have h₀ : 0 ≤ Real.pi / 2^(m+3) := by positivity
  cases h : x 0 <;> simp only [highAngle,h,Bool.toNat_false,Bool.toNat_true,Nat.cast_zero,
    Nat.cast_one,mul_zero,mul_one,abs_le] <;> constructor <;> linarith [Real.pi_le_four,Real.pi_pos]

theorem diagonal_printer {f : α → Bits 1 → ℝ} (hp : Small p)
    (hf : ∀ x, Printable (fun i => f i x)) (hb : ∀ i x, |f i x| ≤ 4) :
    ∃ A : α → Numerators 1, Fast A ∧ ∀ i, Accurate (diag (f i)) (A i) (p i) := by
  apply matrix_printer _ hp
  intro x y
  have he (i : α) : entry 1 (diag (f i)) x y =
      Complex.exp ((f i x : ℂ) * Complex.I) * (EuclideanSpace.single y 1 : Space 1) x := rfl
  by_cases h : x = y
  · subst y
    simp only [he,PiLp.single_apply,if_true,mul_one,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    exact ⟨@Printable.cosine α _ _ (hf x) (fun i => hb i x),
      @Printable.sine α _ _ (hf x) (fun i => hb i x)⟩
  · simp only [he,PiLp.single_apply,if_neg h,mul_zero,Complex.zero_re,Complex.zero_im]
    exact ⟨@printable_exact α _ _ Exact.zero,@printable_exact α _ _ Exact.zero⟩

structure ShiftTables where
  line : Ix × Ix → Numerators 1
  high : Ix × Ix → Numerators 1
  fl : Fast line
  fh : Fast high
  al : ∀ z, Accurate (diag (lineAngle z.1.val)) (line z) z.2.val
  ah : ∀ z, Accurate (diag (highAngle z.1.val)) (high z) z.2.val

set_option maxHeartbeats 1900000
theorem shift_tables : Nonempty ShiftTables := by
  have f := fast_id (α:=Ix × Ix)
  have hn := Small.of_fast f.fst
  have hp := Small.of_fast f.snd
  obtain ⟨L,fl,al⟩ := @diagonal_printer (Ix × Ix) _ (fun z => z.2.val) (fun z => lineAngle z.1.val) hp
    (fun x => @line_printable (Ix × Ix) _ (fun z => z.1.val) hn x) (fun _ => line_bound _)
  obtain ⟨H,fh,ah⟩ := @diagonal_printer (Ix × Ix) _ (fun z => z.2.val) (fun z => highAngle z.1.val) hp
    (fun x => @high_printable (Ix × Ix) _ (fun z => z.1.val) hn x) (fun _ => high_bound _)
  exact ⟨L,H,fl,fh,al,ah⟩

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge TM Tape
section

/-! # Serialize the exact ramp recursion and its signed top wire -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model

open Computability Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open A2TM BinaryQFT SmallEraseTM
open TMPlaceCore (cat fast_unsigned)
open Polynomial (X eval_X)
open scoped Classical Real
variable {α : Type} [Data α]
variable {n m p : ℕ}

theorem describe_line (i : Fin n) (U : UnitaryOn 1)
    (A : Numerators 1) (h : Accurate U A p) :
    Describes p (localGate (oneWire i) (.inl rfl) U) (recordOne i.val A) := by
  let g := localGate (oneWire i) (.inl rfl) U
  refine ⟨A,h,?_⟩
  have hw : TMParse.wire g 0 = i.val := by
    change (localLayout (oneWire i) (.inl 0)).val = i.val
    rw [layout_active]
    rfl
  rw [TMMatrix.record_eq g A,(TMParse.one_heading g rfl).1,hw]
  rfl

theorem ramp_stream (T : ShiftTables) (w : Fin m ↪ Fin n) (f : ℕ → Tape)
    (hf : ∀ i : Fin m, f i.val = recordOne (w i).val (T.line (⟨m-i.val⟩,⟨p⟩))) :
    Stream p (ramp w (-Real.pi/2^m)) ((List.range m).flatMap f) := by
  induction m generalizing f with
  | zero => exact Stream.empty p n
  | succ m ih =>
    rw [ramp,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    apply Stream.cons
    · have h := hf 0
      simp only [Fin.val_zero,Nat.sub_zero] at h
      rw [h,neg_div]
      exact describe_line (w 0) _ _ (T.al (⟨m+1⟩,⟨p⟩))
    · rw [show 2*(-Real.pi/2^(m+1)) = -Real.pi/2^m by rw [pow_succ]; field_simp]
      apply ih (tail w)
      intro i
      have h := hf i.succ
      rw [Fin.val_succ,Nat.succ_sub_succ_eq_sub] at h
      exact h

def shiftTape (T : ShiftTables) (n p : ℕ) : Tape :=
  (List.range (n+1)).flatMap (fun i =>
    recordOne i (T.line (⟨n+1-i⟩,⟨p⟩))) ++ recordOne n (T.high (⟨n⟩,⟨p⟩))

theorem shift_stream (T : ShiftTables) (n p : ℕ) :
    Stream p (gridShift n) (shiftTape T n p) := by
  unfold gridShift adjustment shiftTape
  apply Stream.append
  · exact ramp_stream T _ _ (fun _ => rfl)
  · apply Stream.single
    have h : (fun x : Bits 1 => Real.pi * (x 0).toNat + -Real.pi / (4*2^(n+1))) =
        highAngle n := by
      funext x
      unfold highAngle
      rw [show 4*(2:ℝ)^(n+1) = 2^(n+3) by ring,neg_div,sub_eq_add_neg]
    rw [h]
    exact describe_line (Fin.last n) _ _ (T.ah (⟨n⟩,⟨p⟩))

theorem shift_tape_fast {u v : α → ℕ} (T : ShiftTables) (hu : Small u) (hv : Small v) :
    Fast (fun x => shiftTape T (u x) (v x)) := by
  have h := fast_id (α:=α × Ix)
  have hi := Small.of_fast h.snd
  have he := ((hu.add (Small.const 1)).comp h.fst).sub hi
  have hp := hv.comp h.fst
  have hn := hu.binary
  unfold A2TM.Small at he hp
  have hrow := fast_range (hu.add (Small.const 1)) (fun x i =>
    recordOne i (T.line (⟨u x+1-i⟩,⟨v x⟩)))
    (fast_recordOne hi.binary (T.fl.comp (he.pair hp)))
  unfold A2TM.Small at hu hv
  exact cat hrow (fast_recordOne hn (T.fh.comp (hu.pair hv)))

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge TM Grid
section

/-! # Definition 2.1 for the physical centered DFT and its adjoint on all positive widths -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model

open Computability Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open A2TM BinaryQFT SmallEraseTM
open TMPlaceCore (cat fast_unsigned)
open Polynomial (X eval_X)
open scoped Classical Real
variable {α : Type} [Data α] {n d p j i : α → ℕ}

theorem shift_input :
    Writes (charge parameters gridShift) (query parameters)
      (fun t => code (Ix.mk t.1,Ix.mk t.2)) := by
  have hs : Poly (fun t => unsigned (TMParse.number t)) :=
    fast_unsigned.comp TMParse.number_fast
  have hm : Writes (charge parameters gridShift) (query parameters) (fun t => unsigned t.1) := by
    have h := hs.apply (query_bound parameters gridShift)
    simpa only [query_eq,TMParse.number_unsigned] using h
  have hp : Writes (charge parameters gridShift) (query parameters) (fun t => unsigned t.2) := by
    have h := Poly.apply (show Poly TMParse.rest from TMParse.rest_fast) (query_bound parameters gridShift)
    simpa only [query_eq,TMParse.rest_unsigned] using h
  have hm' : Writes (charge parameters gridShift) (query parameters) (fun t => code (Ix.mk t.1)) := by
    apply EffectiveLibraryArithmetic.decode (n:=fun t : ℕ × ℕ => t.1) hm X
    intro t
    have he : t.1 ≤ (gridShift t.1).length := by
      rw [gridShift,adjustment_cost]
      omega
    rw [eval_X,charge]
    omega
  have hp' : Writes (charge parameters gridShift) (query parameters) (fun t => code (Ix.mk t.2)) :=
    EffectiveLibraryArithmetic.decode (n:=fun t : ℕ × ℕ => t.2) hp X
      (fun t => by rw [eval_X,charge]; omega)
  exact EffectiveLibraryInteger.tuple hm' hp'

theorem uniform_gridShift : Generation.Uniform parameters (fun n => n+1) gridShift := by
  obtain ⟨T⟩ := shift_tables
  have hi := fast_id (α:=Ix × Ix)
  have hn := Small.of_fast hi.fst
  have ht := cat (fast_unsigned.comp (hn.add (Small.const 1)).binary)
    (shift_tape_fast T hn (Small.of_fast hi.snd))
  apply (uniform_iff _ _).mpr
  refine ⟨_,ht.apply (u:=fun t : ℕ × ℕ => (Ix.mk t.1,Ix.mk t.2)) shift_input,?_⟩
  intro t
  obtain ⟨ts,hs,he⟩ := shift_stream T t.1 t.2
  exact ⟨ts,hs,congrArg (fun s => unsigned (t.1+1) ++ s) he⟩

theorem uniform_gridTransform : Generation.Uniform parameters (fun n => n+1) gridTransform := by
  have hs : Fast (fun n : ℕ => n+1) :=
    EffectiveLibraryBinary.nat_add.comp (fast_id.pair (fast_const 1))
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append uniform_gridShift
    (SmallUniform.uniform_reindex uniform_binary_inverse hs)) uniform_gridShift

theorem uniform_gridTransform_inverse : Generation.Uniform parameters (fun n => n+1)
    (fun n => dagger (gridTransform n)) := TMAdjoint.uniform_dagger uniform_gridTransform

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge TM Grid Bank
section

/-! # A single binary-input printer for every positive number of oscillator axes

Each axis is a contiguous register.  The rows are visited from the last
axis down to the first, exactly as in the physical grid recursion. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model

open Computability Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open A2TM BinaryQFT SmallEraseTM
open TMPlaceCore (cat fast_unsigned)
open Polynomial (X eval_X)
open scoped Classical Real
variable {α : Type} [Data α]
open SmallUniform (block block_length uniform_block uniform_range uniform_reindex)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
variable {n m p : ℕ}

theorem row_fit (n p j : ℕ) : (n-j)*(p+1)+(p+1) ≤ (n+1)*(p+1) := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.sub_le n j))

def axisRow (n p j : ℕ) : Circuit ((n+1)*(p+1)) :=
  block ((n-j)*(p+1)) (row_fit n p j) (gridTransform p)

def gridBank (n p : ℕ) := (List.range (n+1)).flatMap (axisRow n p)

theorem axis_length (n p j : ℕ) : (axisRow n p j).length = (gridTransform p).length :=
  block_length _ _ _

theorem gridBank_length (n p : ℕ) : (gridBank n p).length = (n+1)*(gridTransform p).length := by
  have e (s : List ℕ) : (s.flatMap (axisRow n p)).length = s.length*(gridTransform p).length := by
    induction s with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_cons,List.length_append,axis_length,ih,Nat.succ_mul,
        Nat.add_comm]
  rw [gridBank,e,List.length_range]

theorem gridBank_size (n p : ℕ) :
    n+1 ≤ (gridBank n p).length ∧
    (gridBank n p).length ≤ (n+1)*((p+1)^2+3*(p+1)+2) := by
  rw [gridBank_length]
  refine ⟨?_,Nat.mul_le_mul_left _ (grid_cost p)⟩
  have h : 1 ≤ (gridTransform p).length := by
    rw [gridTransform,List.length_append,gridShift,adjustment_cost]
    omega
  simpa using Nat.mul_le_mul_left (n+1) h

theorem uniform_gridBank {u v : ℕ → ℕ} (hu : Fast u) (hv : Fast v) :
    Generation.Uniform parameters (fun i => (u i+1)*(v i+1))
      (fun i => gridBank (u i) (v i)) := by
  have hn := nat_add.comp (hu.pair (fast_const 1))
  have hp := nat_add.comp (hv.pair (fast_const 1))
  have hw := nat_mul.comp (hn.pair hp)
  have hi := TMPair.unpair.fst
  have hj := TMPair.unpair.snd
  have hx := nat_sub.comp ((hu.comp hi).pair hj)
  have ha := nat_mul.comp (hx.pair (hp.comp hi))
  have hrow := uniform_block (uniform_reindex uniform_gridTransform (hv.comp hi))
    ha (hw.comp hi) (fun z => row_fit (u z.unpair.1) (v z.unpair.1) z.unpair.2)
  exact uniform_range (w:=fun i => (u i+1)*(v i+1))
    (fun i => axisRow (u i) (v i)) hw hn (fun i => (gridBank_size _ _).1) hrow

theorem uniform_gridBank_inverse {u v : ℕ → ℕ} (hu : Fast u) (hv : Fast v) :
    Generation.Uniform parameters (fun i => (u i+1)*(v i+1))
      (fun i => dagger (gridBank (u i) (v i))) :=
  TMAdjoint.uniform_dagger (uniform_gridBank hu hv)

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Loader
section

/-! # Definition 2.1 for the entire coefficient preparation and its inverse

Write k = pair (pair (r-1) (q-1)) d in binary. The precision d is
charged to the gate count. The unary counters for computing the fixed
point scalar are generated from the binary input. The requested gate
precision is independent of d.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.DigitalPulse.Arithmetic
open Model Model.Generation SmallEraseTM A2TM EffectiveLibraryBits
open EffectiveLibraryTime (Writes Poly query query_bound uniform_iff)
open EffectiveLibraryBinary (magnitude)
open TMPlaceCore (cat fast_unsigned)
open Polynomial (X eval_X)
open scoped Classical

def key (r q d : ℕ) := Nat.pair (Nat.pair (r-1) (q-1)) d

def specification (k d : ℕ) : Request := (k.unpair.1.unpair,⟨2*d⟩,⟨work d⟩)
def extent (k : ℕ) := work k.unpair.2 + 3
def prepare (Z : Request → ℤ) (k : ℕ) : Circuit (extent k) :=
  bank (extent k) (Z (specification k k.unpair.2)).natAbs

theorem prepare_length (Z : Request → ℤ) (k : ℕ) :
    (prepare Z k).length = extent k := bank_length _ _

theorem fast_specification :
    Fast (fun x : ℕ × Ix => specification x.1 x.2.val) := by
  have h := fast_id (α:=ℕ × Ix)
  have hd := Small.of_fast h.snd
  have hk := TMPair.unpair.comp h.fst
  exact (TMPair.unpair.comp hk.fst).pair (((Small.const 2).mul hd).pair
    (((Small.const 5).mul hd).add (Small.const 1)))

abbrev RecordInput := (ℕ × Ix) × Ix

def arg (t : ℕ × ℕ) : RecordInput := ((t.1,⟨t.1.unpair.2⟩),⟨t.2⟩)

theorem parse_arg (Z : Request → ℤ) :
    Writes (EffectiveLibraryTime.charge parameters (prepare Z)) (query parameters)
      (fun t => code (arg t)) := by
  let w := EffectiveLibraryTime.charge parameters (prepare Z)
  have hk : Writes w (query parameters) (fun t => code t.1) := by
    have h := Poly.apply (show Poly (fun s => code (TMParse.number s)) from TMParse.number_fast)
      (query_bound parameters (prepare Z))
    simpa only [query_eq,TMParse.number_unsigned] using h
  have hd := (fast_unsigned.comp TMPair.unpair.snd).apply (u:=fun t : ℕ × ℕ => t.1) hk
  have hd' : Writes w (query parameters) (fun t => code (Ix.mk t.1.unpair.2)) := by
    apply EffectiveLibraryArithmetic.decode (n:=fun t : ℕ × ℕ => t.1.unpair.2) hd X
    intro t
    rw [eval_X]
    unfold w EffectiveLibraryTime.charge
    rw [prepare_length,extent,work]
    omega
  have hp := (fast_id (α:=Ix × Ix)).snd.apply (u:=input) (parse (prepare Z))
  exact EffectiveLibraryInteger.tuple (f:=fun t : ℕ × ℕ => (t.1,Ix.mk t.1.unpair.2))
    (g:=fun t => Ix.mk t.2) (EffectiveLibraryInteger.tuple hk hd') hp

theorem prepare_uniform {Z : Request → ℤ} (hZ : Fast Z) :
    Generation.Uniform parameters extent (prepare Z) := by
  choose T ht he using bit_printer
  have h := fast_id (α:=RecordInput)
  have hd := Small.of_fast h.fst.snd
  have hw := (((Small.const 5).mul hd).add (Small.const 1)).add (Small.const 3)
  have hz := magnitude.comp (hZ.comp (fast_specification.comp h.fst))
  have hp := Small.of_fast h.snd
  have hh := cat (fast_unsigned.comp hw.binary) (bank_fast T ht hw hz hp)
  apply (uniform_iff _ _).mpr
  refine ⟨_,hh.apply (u:=arg) (parse_arg Z),?_⟩
  intro t
  obtain ⟨ts,h₁,h₂⟩ := bank_stream T he (extent t.1)
    (Z (specification t.1 t.1.unpair.2)).natAbs t.2
  exact ⟨ts,h₁,congrArg (fun s => unsigned (extent t.1) ++ s) h₂⟩

theorem prepare_inverse_uniform {Z : Request → ℤ} (hZ : Fast Z) :
    Generation.Uniform parameters extent (fun k => dagger (prepare Z k)) :=
  TMAdjoint.uniform_dagger (prepare_uniform hZ)

def bankWord (Z : Request → ℤ) (k : ℕ) : BitVec (extent k) :=
  BitVec.ofNat (extent k) (Z (specification k k.unpair.2)).natAbs

theorem prepared (Z : Request → ℤ) (k : ℕ) :
    let src := NandCompiler.ket (NandCompiler.zeros (extent k))
    let dst := NandCompiler.ket (BitCircuit.code (bankWord Z k))
    run (prepare Z k) src = dst ∧ run (dagger (prepare Z k)) dst = src :=
  ⟨bank_run _ _,bank_unrun _ _⟩

theorem coefficient_cap {r q : ℕ} (hr : 0 < r) (hq : 0 < q) (κ : ℕ) :
    coeff r q κ ≤ 1 := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hk : 1 ≤ (2:ℝ)^κ := one_le_pow₀ (by norm_num)
  have hm : 4 ≤ 4*(r:ℝ)*2^κ*((q:ℝ)^2) := by
    rw [mul_assoc 4,mul_assoc 4]
    exact le_mul_of_one_le_right (by norm_num)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hr' hk)
        (one_le_pow₀ hq'))
  apply Real.sqrt_le_iff.mpr
  rw [one_pow]
  exact ⟨zero_le_one,(div_le_one (by positivity)).mpr (Real.pi_le_four.trans hm)⟩

theorem word_numerator {r q κ f : ℕ} (hr : 0 < r) (hq : 0 < q)
    (z : ℤ) (hz : AccurateReal (coeff r q κ) z f) :
    (BitVec.ofNat (f+3) z.natAbs).toInt = |z| := by
  have hp := coeff_pos hr hq κ
  have hu := coefficient_cap hr hq κ
  have hn : |(z:ℝ)| ≤ (2:ℝ)^f * 2 := by
    have h₁ := abs_le.mp hz
    have h₂ : 1 ≤ (2:ℝ)^f := one_le_pow₀ (by norm_num)
    rw [abs_le]
    constructor <;> nlinarith
  rw [← BitVec.ofInt_natCast,Int.natCast_natAbs]
  exact ShearGatesAccuracy.word_exact le_rfl _ (by simpa using hn)

theorem coefficient_plan :
    ∃ Z : Request → ℤ, Fast Z ∧ Generation.Uniform parameters extent (prepare Z) ∧
      Generation.Uniform parameters extent (fun k => dagger (prepare Z k)) ∧
      ∀ (r q d : ℕ), 0 < r → 0 < q → r ≤ 2^d → q ≤ 2^d →
        |gain r q (2*d) (work d) (bankWord Z (key r q d)).toInt - 1| ≤ ((2:ℝ)^d)⁻¹ := by
  obtain ⟨Z,hZ,h⟩ := coeff_machine
  refine ⟨Z,hZ,prepare_uniform hZ,prepare_inverse_uniform hZ,?_⟩
  intro r q d hr hq hr' hq'
  have ht := h (request r q d)
  simp only [request,Nat.sub_add_cancel hr,Nat.sub_add_cancel hq] at ht
  have hz : (bankWord Z (key r q d)).toInt = |Z (request r q d)| := by
    simp only [bankWord,key,extent,specification,Nat.unpair_pair]
    change (BitVec.ofNat (work ((Nat.pair (Nat.pair (r-1) (q-1)) d).unpair.2) + 3)
      (Z (request r q d)).natAbs).toInt = _
    rw [Nat.unpair_pair]
    exact word_numerator (κ:=2*d) hr hq _ ht
  have ha : gain r q (2*d) (work d) |Z (request r q d)| =
      |gain r q (2*d) (work d) (Z (request r q d))| := by
    rw [gain,gain,abs_div,abs_div,abs_of_pos (coeff_pos hr hq _),
      abs_of_pos (by positivity : (0:ℝ) < 2^work d),Int.cast_abs]
  rw [hz,ha]
  have he := gain_bits (e:=d) hr hq hr' hq' (by unfold work; omega) ht
  simpa only [abs_one,request] using (abs_abs_sub_abs_le_abs_sub _ _).trans he

end FourierSchur.DigitalPulse.Arithmetic

end
end

-- Digital Pulse Feed
section

/-! # Supplying and clearing the normalization register around the pulse

The coefficient is an ordinary quantum input of the modular arithmetic.
It is written by the uniformly generated bit bank and removed by its
adjoint. The arithmetic and the tensor call retain these wires.
-/
set_option autoImplicit false
set_option maxHeartbeats 880000
noncomputable section
namespace FourierSchur.DigitalPulse.Arithmetic
open BitCircuit IntegerGates RoutingCircuit Model NandCompiler
open SmallCycleControl (tagged change_tag)
open ShearGatesWords
open TensorCall (InputWidth)
open scoped Classical
variable {r κ τ b f w g q t : ℕ} {P δ : ℝ}

abbrev Feed (r κ τ t : ℕ) := BitVec t × Input r κ τ

def fed (b f : ℕ) (x : Feed r κ τ t) := output b f x.1.toInt x.2

theorem fed_entry (hk : 1 ≤ κ) (ht : 1 ≤ t) (i j : Fin b) (im : Bool) :
    Enc w (fun x : Feed r κ τ t => value x.1.toInt x.2 i j im) (40*unit κ w) := by
  have a := From.self (fun x : Feed r κ τ t => x)
  have hd := BitArithmetic.gate (· && ·) (from_id a.snd.fst.snd.fst)
    (from_id a.snd.fst.snd.snd.fst)
  have hx : Enc w (fun x : Feed r κ τ t => number x.2) 0 :=
    Enc.word (by omega : 1 ≤ τ+2) (from_id a.snd.fst.snd.snd.snd.snd.snd)
  have hz : Enc w (fun x : Feed r κ τ t => x.1.toInt) 0 :=
    Enc.word ht (from_id a.fst)
  have h (i j : Fin b) : Enc w (fun x : Feed r κ τ t => crop x.2 i j im)
      (15*unit κ w) := by
    have hu := crop_wires (r:=r) (τ:=τ) (w:=w) hk i j im
    unfold Enc at hu ⊢
    simpa only [zero_add] using hu.comp (HasCost.snd (BitVec t) (Input r κ τ))
  have ho := Enc.choose hd (h j i) (h i j).neg
  have hm := (hz.mul hx).mul ho
  exact (Enc.choose (from_id a.snd.fst.fst) (Enc.const _ _ 0) hm).widen (by unfold unit; omega)

theorem fed_cost (r b τ f : ℕ) (hk : 1 ≤ κ) (ht : 1 ≤ t) :
    HasCost (fed (r:=r) (κ:=κ) (τ:=τ) (t:=t) b f) (budget b κ τ f) := by
  have h (im : Bool) := MatrixCircuit.table
    (fun x : Feed r κ τ t => fun i j : Fin b => BitVec.ofInt (f+τ+3) (value x.1.toInt x.2 i j im))
    (s:=40*unit κ (f+τ+3)) (fun i j => fed_entry hk ht i j im)
  exact (h false).pair (h true)

theorem prepare_reach (Z : Request → ℤ) (k : ℕ) :
    Reach (fun _ : Unit => ket (zeros (extent k))) (fun _ => ket (code (bankWord Z k)))
      (extent k) := by
  refine ⟨_,le_rfl,le_rfl,Nat.le_add_right _ _,Nat.le_add_right _ _,prepare Z k,
    (prepare_length Z k).le,?_⟩
  intro i
  rw [ReachPad_self,ReachPad_self]
  exact (prepared Z k).1

theorem supply {A X : Type} [Encoding A] {n : ℕ} (Z : Request → ℤ) (k : ℕ)
    (a : X → A) (v : X → Space n) :
    Reach (fun x => tagged (join (zeros (extent k)) (code (a x))) (v x))
      (fun x => tagged (code (bankWord Z k,a x)) (v x)) (extent k) := by
  have h := ((prepare_reach Z k).reindex (fun _ : X => ())).right (fun x => code (a x))
  simp only [ShuffleLift.slot_ket] at h
  apply change_tag _ v
  simp only [GridFlagAux.code_pair]
  exact h

def bankLoad (r b κ τ f t : ℕ) :=
  loadCost (Feed r κ τ t) (Block b (f+τ+3)) (InputWidth (b^2) b) (budget b κ τ f)

theorem use_bank (g : ℕ) (hr : 2*r ≤ b) (hr' : 0 < r) (hb : 2 ≤ b)
    (hq : 0 < q) (hk : 1 ≤ κ) (ht : 1 ≤ t) (z : BitVec t) {e : ℕ}
    (ha : |gain r q κ f z.toInt - 1| ≤ ((2:ℝ)^e)⁻¹)
    (h : RoutedBoth (fun x : Group (2*r) b q (loss r q κ e) => x.src hb (f+τ))
      (fun x => x.dst hb (f+τ)) P δ) :
    RoutedBoth (fun x : Frame g r b q κ τ => tagged (code (z,x.reg)) (x.initial hr hb))
      (fun x => tagged (code (z,x.reg)) (x.final hr hb))
      (bankLoad r b κ τ f t + P + bankLoad r b κ τ f t) δ := by
  refine use_clean (X:=Frame g r b q κ τ) (P:=P) (δ:=δ)
    (fed b f) (fed_cost r b τ f hk ht) (fun x : Frame g r b q κ τ => (z,x.reg))
    (fun x => x.initial hr hb) (fun x => x.final hr hb) ?_
  obtain ⟨N,hx,hy,c,hc,he⟩ := h
  refine ⟨N,hx,hy,c,hc,?_⟩
  intro D
  have hd := he (D.group hr ha)
  dsimp only at hd
  rw [Group.dst_exponential,Group.src,D.control hr hr' hq hk ha] at hd
  exact hd

def preparedPrice (r b κ τ f t : ℕ) (P : ℝ) :=
  (t:ℝ) + (bankLoad r b κ τ f t + P + bankLoad r b κ τ f t) + t

def stageIn (t : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b) (x : Frame g r b q κ τ) :=
  tagged (join (zeros t) (code x.reg)) (x.initial hr hb)

def stageOut (t : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b) (x : Frame g r b q κ τ) :=
  tagged (join (zeros t) (code x.reg)) (x.final hr hb)

theorem prepared_stage (g : ℕ) (hr : 2*r ≤ b) (hr' : 0 < r) (hb : 2 ≤ b)
    (hq : 0 < q) (hk : 1 ≤ κ) (Z : Request → ℤ) (k : ℕ) {e : ℕ}
    (ha : |gain r q κ f (bankWord Z k).toInt - 1| ≤ ((2:ℝ)^e)⁻¹)
    (h : RoutedBoth (fun x : Group (2*r) b q (loss r q κ e) => x.src hb (f+τ))
      (fun x => x.dst hb (f+τ)) P δ) :
    RoutedBoth (stageIn (g:=g) (q:=q) (κ:=κ) (τ:=τ) (extent k) hr hb)
      (stageOut (extent k) hr hb) (preparedPrice r b κ τ f (extent k) P) δ := by
  have hp := supply Z k (Frame.reg (r:=r) (g:=g) (b:=b) (q:=q) (κ:=κ) (τ:=τ))
    (fun x => x.initial hr hb)
  have hu := supply Z k (Frame.reg (r:=r) (g:=g) (b:=b) (q:=q) (κ:=κ) (τ:=τ))
    (fun x => x.final hr hb)
  obtain ⟨N,hx,hy,c,hc,he⟩ := use_bank (t:=extent k) (f:=f) (τ:=τ) (e:=e) g hr hr' hb hq hk (by unfold extent; omega)
    (bankWord Z k) ha h
  have hs : Routed (fun x : Frame g r b q κ τ => tagged (code (bankWord Z k,x.reg)) (x.initial hr hb))
      (fun x => tagged (code (bankWord Z k,x.reg)) (x.final hr hb))
      (bankLoad r b κ τ f (extent k) + P + bankLoad r b κ τ f (extent k)) δ :=
    ⟨N,hx,hy,c,hc,fun x => (he x).1⟩
  have hw := hp.close.routed.trans hs
  apply Routed.both
  have hv := hw.trans hu.symm.close.routed
  rw [zero_add,add_zero] at hv
  exact hv

/-- The coefficient tape and its adjoint have full Definition 2.1
    printers. The remaining computational circuit is charged separately. -/
theorem generated_stage :
    ∃ Z : Request → ℤ, EffectiveLibraryBits.Fast Z ∧
    Generation.Uniform SmallEraseTM.parameters extent (prepare Z) ∧
    Generation.Uniform SmallEraseTM.parameters extent (fun k => dagger (prepare Z k)) ∧
    ∀ (g r b q d τ : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b),
      0 < r → 0 < q → 1 ≤ d → r ≤ 2^d → q ≤ 2^d →
      ∀ P δ : ℝ,
      RoutedBoth (fun x : Group (2*r) b q (loss r q (2*d) d) => x.src hb (work d+τ))
        (fun x => x.dst hb (work d+τ)) P δ →
      let k := key r q d
      (|gain r q (2*d) (work d) (bankWord Z k).toInt - 1| ≤ ((2:ℝ)^d)⁻¹) ∧
      RoutedBoth (stageIn (g:=g) (q:=q) (κ:=2*d) (τ:=τ) (extent k) hr hb)
        (stageOut (extent k) hr hb) (preparedPrice r b (2*d) τ (work d) (extent k) P) δ := by
  obtain ⟨Z,hZ,hu,hv,he⟩ := coefficient_plan
  refine ⟨Z,hZ,hu,hv,?_⟩
  intro g r b q d τ hr hb hr' hq hd hrd hqd P δ h
  exact ⟨he r q d hr' hq hrd hqd,prepared_stage (f:=work d) (τ:=τ) g hr hr' hb hq (by omega)
    Z (key r q d) (he r q d hr' hq hrd hqd) h⟩

/-- A single normalization rule works at every precision and on all
    routed registers. The gate bill includes two preparations, two
    arithmetic passes and q direct implementations of the tensor call. -/
theorem prepared_explicit {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ Z : Request → ℤ, EffectiveLibraryBits.Fast Z ∧
    Generation.Uniform SmallEraseTM.parameters extent (prepare Z) ∧
    Generation.Uniform SmallEraseTM.parameters extent (fun k => dagger (prepare Z k)) ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (g r b q τ : ℕ) (L : ℝ) (hr : 2*r ≤ b) (hb : 2 ≤ b),
      0 < r → 0 < q → 1 ≤ L → 6*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) → τ ≤ digits A c L →
      let d := digits A c L
      let k := key r q d
      (|gain r q (2*d) (work d) (bankWord Z k).toInt - 1| ≤ ((2:ℝ)^d)⁻¹) ∧
      RoutedBoth (stageIn (g:=g) (q:=q) (κ:=2*d) (τ:=τ) (extent k) hr hb)
        (stageOut (extent k) hr hb) (preparedPrice r b (2*d) τ (work d) (extent k)
          (q*directCharge F B s E b σ A c L)) (Real.exp (-A*L)) := by
  obtain ⟨Z,hZ,hu,hv,he⟩ := generated_stage
  obtain ⟨F,B,s,E,hF,hB,h⟩ := direct_cost hσ (by linarith : 0 < A+c+2) (by linarith : 0 < c)
  refine ⟨Z,hZ,hu,hv,F,B,s,E,hF,hB,?_⟩
  intro g r b q τ L hr hb hr' hq hL hL' hb' hq' ht
  let _ : NeZero r := ⟨hr'.ne'⟩
  let d := digits A c L
  obtain ⟨hd,hm,_⟩ := bits_control hA hc hL
  have hq'' : q ≤ 2^d := by exact_mod_cast hq'.trans hm
  have hr'' : r ≤ 2^d :=
    (by omega : r ≤ b).trans (by exact_mod_cast hb'.trans hm)
  refine he g r b q d τ hr hb hr' hq hd hr'' hq'' _ _ ?_
  have he' := loss_bound hA hc hL (by linarith) hr hb hb' hq'
  have hd' : precision A c L ≤ work (digits A c L) + τ := by
    have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hs : precision A c L ≤ digits A c L :=
      Nat.ceil_mono (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith : 0 ≤ L)) hp.le)
    unfold work
    omega
  obtain ⟨hm',herr⟩ := precision_bound hA hL hb hq hb' hq' (loss_nonneg _ _ _ _) he' hd'
  obtain ⟨N,hx,hy,circ,hc',hstep⟩ := h (2*r) b q _ L _ hb hq hL hb'
    (work_bound hA hc hL hL' ht) hm'
  exact ⟨N,hx,hy,circ,hc',fun x => ⟨(hstep x).1.trans herr,(hstep x).2.trans herr⟩⟩

end FourierSchur.DigitalPulse.Arithmetic

end
end

-- Digital Pulse Edge Round
section

/-!
# The rounded promise of Algorithm 7.2

The norm bound applies to the unencoded rounded padded matrix. In
particular no conclusion is drawn by testing a modular decoder, whose
integer fields could have wrapped. The two physical sign conventions
preserve the promise for every real time, including rounding ties.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

variable {u b k q d j : ℕ} {η ε δ B t : ℝ}

def padMatrix (e : Fin u ↪ Fin b) (t : ℝ) (q d k : ℕ) (Z : Mat u) : Mat b :=
  if k = 0 then 0 else ((t / q : ℝ) • extend e Z).map (rounded d)

theorem pulse_signed (e : Fin u ↪ Fin b) (dual : Bool) (t : ℝ) (q : ℕ) (Z : Mat u) :
    pulse e dual t q Z = signedMatrix dual ((t/q:ℝ) • extend e Z) := by
  cases dual
  · simp [pulse,signedMatrix,extend]
  · simp [pulse,signedMatrix,Arithmetic.extend_swap,Matrix.transpose_smul]

theorem signed_rounded (dual : Bool) (Z : Mat b) (d : ℕ) :
    (signedMatrix dual Z).map (rounded d) = signedMatrix dual (Z.map (rounded d)) := by
  cases dual
  · ext i j
    exact rounded_neg d (Z i j)
  · rfl

theorem rounded_norm (e : Fin u ↪ Fin b) (dual : Bool) (hk : 0 < k) {Z : Mat u}
    (hz : ‖padMatrix e t q d k Z‖ ≤ 1) :
    ‖(pulse e dual t q Z).map (rounded d)‖ ≤ 1 := by
  rw [padMatrix,if_neg hk.ne'] at hz
  rw [pulse_signed,signed_rounded]
  exact (signed_le _ _).trans hz

theorem pulse_norm (e : Fin u ↪ Fin b) (dual : Bool) (hk : 0 < k) {Z : Mat u}
    (hz : ‖padMatrix e t q d k Z‖ ≤ 1) :
    ‖pulse e dual t q Z‖ ≤ 1 + b * ((2:ℝ)^d)⁻¹ := by
  let H := pulse e dual t q Z
  refine (norm_le_norm_sub_add H (H.map (rounded d))).trans ?_
  rw [norm_sub_rev,add_comm (1:ℝ)]
  exact add_le_add (matrix_error d H) (rounded_norm e dual hk hz)

theorem pad_eq (e : Fin u ↪ Fin b) (dual : Bool) {Z : Mat u}
    (hz : ‖padMatrix e t q d k Z‖ ≤ 1) :
    decode d (pad e dual t q d k Z) = signedMatrix dual (padMatrix e t q d k Z) := by
  by_cases hk : k = 0
  · subst k
    rw [decode_empty]
    cases dual <;> simp [signedMatrix,padMatrix]
  have hn := rounded_norm e dual (Nat.pos_of_ne_zero hk) hz
  rw [pad,if_neg hk,digital_exact hn,pulse_signed,signed_rounded,padMatrix,if_neg hk]

theorem pad_self (e : Fin u ↪ Fin b) {Z : Mat u} (hs : IsSelfAdjoint Z) (t : ℝ) (q d k : ℕ) :
    IsSelfAdjoint (padMatrix e t q d k Z) := by
  unfold padMatrix
  split
  · exact IsSelfAdjoint.zero _
  apply round_self
  rw [IsSelfAdjoint,star_smul,star_trivial,show star (extend e Z) = _ from extend_self e hs]

theorem pad_missing (e : Fin u ↪ Fin b) (Z : Mat u) (t : ℝ) (q d k : ℕ)
    (i j : Fin b) (h : i ∉ Set.range e ∨ j ∉ Set.range e) :
    padMatrix e t q d k Z i j = 0 := by
  unfold padMatrix
  split
  · rfl
  rw [Matrix.map_apply,Matrix.smul_apply,extend_outside _ _ _ _ h,smul_zero,rounded_zero]

structure Group (u b q d : ℕ) where
  e : Fin u ↪ Fin b
  k : Fin (b^2+1)
  dual : Bool
  t : ℝ
  Z : Mat u
  x : V k.val u
  hs : IsSelfAdjoint Z
  hz : ‖padMatrix e t q d k.val Z‖ ≤ 1
  hx : ‖x‖ = 1

namespace Group
variable (G : Group u b q d)

def control := pad G.e G.dual G.t q d G.k.val G.Z

def Usable (H : Block b (j+3)) (ε : ℝ) : Prop :=
  (IsSelfAdjoint (decode j H) ∧ ‖decode j H‖ ≤ 1) ∧
    (0 < G.k.val → ‖decode j H - pulse G.e G.dual G.t q G.Z‖ ≤ ε)

theorem direct : G.Usable G.control (b*((2:ℝ)^d)⁻¹) := by
  refine ⟨?_,?_⟩
  · rw [control,pad_eq G.e G.dual G.hz]
    exact ⟨signed_self _ (pad_self G.e G.hs _ _ _ _),(signed_le _ _).trans G.hz⟩
  · intro hk
    rw [control,pad,if_neg hk.ne',digital_exact (rounded_norm G.e G.dual hk G.hz)]
    exact matrix_error _ _
end Group

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Words
section

/-! # Actual powered word matrix and the operator exponential at the boundary -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

variable {u b k q d j : ℕ} {η ε δ B t : ℝ}

open TensorCall (Input exactInput exactOutput)

namespace Group
variable [NeZero b] (G : Group u b q d) {H : Block b (j+3)}

theorem powered (hq : 0 < q) (h : G.Usable H ε) (hk : 0 < G.k.val) :
    ‖target j H ^ q - lifted G.e G.dual G.t G.Z‖ ≤ q * ε := by
  rw [← pulse_pow G.e G.dual G.t G.Z hq]
  exact (repeat_error q h.1.1 (pulse_self G.e G.dual G.t q G.hs)).trans
    (mul_le_mul_of_nonneg_left (h.2 hk) (Nat.cast_nonneg _))

theorem word (hq : 0 < q) (h : G.Usable H ε) :
    ‖wordCall G.k.val j H ^ q - powerMatrix G.k.val (lifted G.e G.dual G.t G.Z)‖ ≤
      G.k.val * (q * ε) := by
  by_cases hk : G.k.val = 0
  · have he (A : Mat b) : powerMatrix 0 A = 1 := by
      rw [← HighestWeight.powerMatrix_one 0 b]
      ext x y
      simp [powerMatrix,Branching.tensorPower]
    rw [wordCall,hk,he,he,one_pow,sub_self,norm_zero,Nat.cast_zero,zero_mul]
  have hu : target j H ∈ unitary (Mat b) := hamiltonian_unitary h.1.1
  rw [wordCall,← wordMatrix_pow]
  exact (tensor_error _ ((unitary _).pow_mem hu q) (lifted_unitary G.e G.dual G.t G.hs)).trans
    (mul_le_mul_of_nonneg_left (G.powered hq h (Nat.pos_of_ne_zero hk)) (Nat.cast_nonneg _))

theorem embedded [NeZero u] (hq : 0 < q) (h : G.Usable H ε) :
    ‖wordCall G.k.val j H ^ q * wordInclusion G.k.val G.e -
      wordInclusion G.k.val G.e * exp ((-Complex.I*(G.t:ℂ)) • J G.k.val G.dual G.Z)‖ ≤
      G.k.val * (q * ε) := by
  rw [← word_target,← word_lifted_act,← Matrix.sub_mul]
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (wordInclusion_le _ G.e)).trans (G.word hq h))

omit [NeZero b] in
def initial (hb : 2 ≤ b) := TensorCall.fixedSrc hb G.k (encodeWord G.e G.x).ofLp

omit [NeZero b] in
def final (hb : 2 ≤ b) := TensorCall.fixedSrc hb G.k
  (wordInclusion G.k.val G.e *ᵥ
    (exp ((-Complex.I*(G.t:ℂ)) • J G.k.val G.dual G.Z) *ᵥ G.x.ofLp))

omit [NeZero b] in
def src (hb : 2 ≤ b) (H : Block b (j+3)) :=
  packet hb G.k H (encodeWord G.e G.x).ofLp

omit [NeZero b] in
def dst (hb : 2 ≤ b) (H : Block b (j+3)) :=
  packet hb G.k H (wordInclusion G.k.val G.e *ᵥ
    (exp ((-Complex.I*(G.t:ℂ)) • J G.k.val G.dual G.Z) *ᵥ G.x.ofLp))

omit [NeZero b] in
def input [NeZero u] (h : G.Usable H ε) : Input (b^2) b (j+3) j :=
  basisInput G.k H (encodeWord G.e G.x) ((encodeWord_norm G.e G.x).trans G.hx) h.1

omit [NeZero b] in
theorem input_eq [NeZero u] (hb : 2 ≤ b) (h : G.Usable H ε) :
    exactInput hb (G.input h) = G.src hb H :=
  packet_start _ _ _ _ _ _

omit [NeZero b] in
theorem output_error [NeZero u] (hb : 2 ≤ b) (hq : 0 < q) (h : G.Usable H ε) :
    ‖exactInput hb (progress (G.input h) q) - G.dst hb H‖ ≤ G.k.val * (q * ε) := by
  let _ : NeZero b := ⟨by omega⟩
  rw [input,packet_progress,dst,packet_norm]
  let U := target j H
  let P := wordInclusion G.k.val G.e
  let W := exp ((-Complex.I*(G.t:ℂ)) • J G.k.val G.dual G.Z)
  change ‖(WithLp.toLp 2 (powerMatrix G.k.val (U^q) *ᵥ (P *ᵥ G.x.ofLp) -
      P *ᵥ (W *ᵥ G.x.ofLp)) : V G.k.val b)‖ ≤ _
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← Matrix.sub_mulVec,wordMatrix_pow]
  refine (Matrix.l2_opNorm_mulVec _ G.x).trans ?_
  rw [G.hx,mul_one]
  exact G.embedded hq h
end Group

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Call
section

/-! # Matrix controls at the exact promise, with the same circuit repeated q times -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

variable {u b k q d j : ℕ} {η ε δ B t : ℝ}

open TensorCall (Input exactInput exactOutput)

variable [NeZero u]

theorem digital_call {X : Type} (hb : 2 ≤ b) (hq : 0 < q)
    (G : X → Group u b q d) (H : X → Block b (j+3)) (hε : 0 ≤ ε)
    (hH : ∀ x, (G x).Usable (H x) ε)
    (h : RoutedBoth (fun x : Input (b^2) b (j+3) j => exactInput hb x)
      (fun x => exactOutput hb x) B δ) :
    RoutedBoth (fun x => (G x).src hb (H x)) (fun x => (G x).dst hb (H x))
      (q*B) (q*δ + (b:ℝ)^2 * (q * ε)) := by
  obtain ⟨N,hx,hy,c,hc,he⟩ := repeated_call hb q h
  apply Routed.both
  refine ⟨N,hx,hy,c,hc,?_⟩
  intro x
  dsimp only
  rw [← (G x).input_eq hb (hH x)]
  have hk : ((G x).k.val:ℝ) ≤ (b:ℝ)^2 := by exact_mod_cast Nat.le_of_lt_succ (G x).k.isLt
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (ReachPad hy (exactInput hb (progress ((G x).input (hH x)) q))) _).trans ?_
  refine add_le_add (he ((G x).input (hH x))).1 ?_
  rw [← map_sub,LinearIsometry.norm_map]
  exact ((G x).output_error hb hq (hH x)).trans (mul_le_mul_of_nonneg_right hk (by positivity))

theorem grouped_call (hb : 2 ≤ b) (hq : 0 < q)
    (h : RoutedBoth (fun x : Input (b^2) b (d+3) d => exactInput hb x)
      (fun x => exactOutput hb x) B δ) :
    RoutedBoth (fun G : Group u b q d => G.src hb G.control) (fun G => G.dst hb G.control)
      (q*B) (q*δ + (b:ℝ)^2 * (q * (b*((2:ℝ)^d)⁻¹))) :=
  digital_call hb hq id Group.control (by positivity) Group.direct h

theorem retained_call (hb : 2 ≤ b) (hq : 0 < q) (hδ : 0 ≤ δ)
    (h : RoutedBoth (fun x : Input (b^2) b (d+3) d => exactInput hb x)
      (fun x => exactOutput hb x) B δ)
    (K : ℕ) {I : Type} [Fintype I] {n : ℕ} (p : I → Bits n) (hp : Function.Injective p) :
    let src := fun G : Group u b q d => G.src hb G.control
    let dst := fun G : Group u b q d => G.dst hb G.control
    let len := fun G : Group u b q d => G.k
    RoutedBoth (branches p (guarded K len src)) (branches p (guarded K len dst))
      (guardedCost (K+b^2) (q*B)) (q*δ + (b:ℝ)^2 * (q * (b*((2:ℝ)^d)⁻¹))) := by
  intro src dst len
  exact add_reference p hp _ _ (by positivity)
    (guarded_use K len src dst (by positivity) (grouped_call hb hq h))

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Machine
section

/-!
# Computing one inward coefficient for every group, without norm tests

Only the binary size inputs and the unary bit lengths enter this machine.
The displacement leaves enough room for any point in the cell, including
those whose ideal rounded matrix lies on the norm-one sphere.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work gain coeff coeff_pos coeff_lower coefficient_cap Request request
  prepare extent key specification bankWord prepare_uniform prepare_inverse_uniform)
open SmallEraseTM EffectiveLibraryBits
open A2TM hiding Request
open Model.Generation (AccurateReal)
open scoped Real
variable {r q κ f d : ℕ} {z : ℤ}

def slack (r d : ℕ) : ℝ := (r:ℝ)*((2:ℝ)^d)⁻¹
def denom (r d : ℕ) : ℝ := 1 + 32 * slack r d
def shift (r q κ f : ℕ) := coeff r q κ / denom r (f-(2*κ+1))

theorem denom_ge (r d : ℕ) : 1 ≤ denom r d := by
  unfold denom slack
  exact le_add_of_nonneg_right (by positivity)

theorem shift_bounds (hr : 0 < r) (hq : 0 < q) (κ f : ℕ) :
    0 < shift r q κ f ∧ shift r q κ f ≤ 1 := by
  have h := denom_ge r (f-(2*κ+1))
  have h' := lt_of_lt_of_le zero_lt_one h
  rw [shift]
  exact ⟨div_pos (coeff_pos hr hq _) h',(div_le_one h').mpr ((coefficient_cap hr hq _).trans h)⟩

theorem coefficient_machine :
    ∃ Z : Request → ℤ, Fast Z ∧ ∀ a,
      AccurateReal (shift (a.1.1+1) (a.1.2+1) a.2.1.val a.2.2.val) (Z a) a.2.2.val := by
  have h := fast_id (α:=Request)
  have nat {g : Request → ℕ} (hg : Fast g) : Exact (fun a => (g a:ℝ)) := by
    simpa using Exact.integer (EffectiveLibraryBinary.nat_cast.comp hg)
  have hr := (nat h.fst.fst).add Exact.one
  have hq := (nat h.fst.snd).add Exact.one
  have hk := Small.of_fast h.snd.fst
  have hf := Small.of_fast h.snd.snd
  have hh := (((Exact.two.mul Exact.two).mul hr).mul (Exact.two.pow hk)).mul (hq.mul hq)
  have hd : Exact (fun a : Request => 4*((a.1.1+1:ℕ):ℝ)*2^a.2.1.val *
      (((a.1.2+1:ℕ):ℝ)^2)) := by
    norm_num [sq] at hh ⊢
    exact hh
  have hl (a : Request) : 1 ≤ 4*((a.1.1+1:ℕ):ℝ)*2^a.2.1.val * (((a.1.2+1:ℕ):ℝ)^2) := by
    have hr : 1 ≤ ((a.1.1+1:ℕ):ℝ) := by push_cast; linarith
    have hq : 1 ≤ ((a.1.2+1:ℕ):ℝ) := by push_cast; linarith
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hr)
        (one_le_pow₀ (by norm_num))) (one_le_pow₀ hq)
  have hc := @Printable.sqrt Request _ _
    (@Printable.divide Request _ _ _ (@printable_pi Request _) hd hl)
  have hw := hf.sub (((Small.const 2).mul hk).add (Small.const 1))
  have hg := Exact.one.add ((Exact.two.pow (Small.const 5)).mul (hr.mul (Exact.two.pow hw).inv))
  have ht : Exact (fun a : Request => denom (a.1.1+1) (a.2.2.val-(2*a.2.1.val+1))) := by
    norm_num [denom,slack] at hg ⊢
    exact hg
  exact Printable.numerators (hc.divide ht (fun _ => denom_ge _ _)) hf

theorem bank_word (hr : 0 < r) (hq : 0 < q) {z : ℤ}
    (hz : AccurateReal (shift r q κ f) z f) :
    (BitVec.ofNat (f+3) z.natAbs).toInt = |z| := by
  obtain ⟨hp,hu⟩ := shift_bounds hr hq κ f
  have hn : |(z:ℝ)| ≤ (2:ℝ)^f * 2 := by
    have h₁ := abs_le.mp hz
    have h₂ : 1 ≤ (2:ℝ)^f := one_le_pow₀ (by norm_num)
    rw [abs_le]
    constructor <;> nlinarith
  rw [← BitVec.ofInt_natCast,Int.natCast_natAbs]
  exact ShearGatesAccuracy.word_exact le_rfl _ (by simpa using hn)

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Theory
section

/-! # Instantiating the tensor routine on the full closed norm promise -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open TensorCall (Input exactInput exactOutput)

theorem direct_accepts {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 0 < c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (b j : ℕ) (L : ℝ) (hb : 2 ≤ b), 1 ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → ((j+3:ℕ):ℝ) ≤ L^c →
      RoutedBoth (fun x : Input (b^2) b (j+3) j => exactInput hb x) (fun x => exactOutput hb x)
        (directCharge F B s E b σ A c L) (Real.exp (-(A+c+2)*L)) := by
  have hA' : 0 < A+c+2 := by linarith
  obtain ⟨B,E,hB,h⟩ := TensorFinal.lemma_3_3 hσ hA' hc
  obtain ⟨F,hF,s,hf⟩ := SmallCapacity.direct
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro b j L hb hL he hj
  apply h (b^2) b (j+3) j L _ hb (by nlinarith) le_rfl hL he (by omega) hj (by omega)
  have hd' : Real.exp (-(A+c+2+12)*L) ≤ 1/10 :=
    (Real.exp_le_exp.mpr (by linarith : -(A+c+2+12)*L ≤ -(A+c+2+10)*L)).trans
      (TensorAccuracy.precision hA' hL).2.1
  obtain ⟨a,circ,hc',hx⟩ := hf (b^2) _ (by nlinarith) (Real.exp_pos _) hd' (fun _ => True)
  exact ⟨a,circ,hc',fun x y hxy hx' => (hx x y hxy hx').1⟩

theorem relax {X : Type} {n m : ℕ} {v : X → Space n} {w : X → Space m} {P η δ : ℝ}
    (h : RoutedBoth v w P η) (he : η ≤ δ) : RoutedBoth v w P δ := by
  obtain ⟨N,hx,hy,C,hC,hv⟩ := h
  exact ⟨N,hx,hy,C,hC,fun x => ⟨(hv x).1.trans he,(hv x).2.trans he⟩⟩

theorem exact_boundary {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (u b q K : ℕ) [NeZero u] (L : ℝ) (hb : 2 ≤ b), 0 < q → 1 ≤ L →
      (A+4*c+2)/Real.log 2 + 4 ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      let d := precision A c L
      let P := directCharge F B s E b σ A c L
      let src := fun G : Group u b q d => G.src hb G.control
      let dst := fun G : Group u b q d => G.dst hb G.control
      let len := fun G : Group u b q d => G.k
      RoutedBoth src dst (q*P) (Real.exp (-A*L)) ∧
      ∀ (I : Type) [Fintype I] (n : ℕ) (p : I → Bits n), Function.Injective p →
        RoutedBoth (branches p (guarded K len src)) (branches p (guarded K len dst))
          (guardedCost (K+b^2) (q*P)) (Real.exp (-A*L)) := by
  obtain ⟨F,B,s,E,hF,hB,h⟩ := direct_accepts hσ hA (by linarith : 0 < c)
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro u b q K hu L hb hq hL hL' hbe hqe d P src dst len
  have hm := (precision_bound hA hL hb hq hbe hqe (η:=0) le_rfl (Real.exp_pos _).le le_rfl).2
  simp only [radius,zero_div,add_zero] at hm
  have ha := h b d L hb hL hbe (precision_power hA hc hL hL')
  have hv : RoutedBoth src dst (q*P) (Real.exp (-A*L)) := relax (grouped_call hb hq ha) hm
  refine ⟨hv,?_⟩
  intro I hI n p hp
  exact add_reference p hp _ _ (Real.exp_pos _).le
    (guarded_use K len src dst (Real.exp_pos _).le hv)

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Gain
section

/-! # Uniform loading and unloading of the attenuated integer coefficient -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work gain coeff coeff_pos coeff_lower coefficient_cap Request request
  prepare extent key specification bankWord prepare_uniform prepare_inverse_uniform)
open SmallEraseTM EffectiveLibraryBits
open A2TM hiding Request request
open Model.Generation (AccurateReal)
open scoped Real
variable {r q κ f d : ℕ} {z : ℤ}

theorem gain_bound (hr : 0 < r) (hq : 0 < q)
    (h : AccurateReal (shift r q κ f) z f) :
    |gain r q κ f z - (denom r (f-(2*κ+1)))⁻¹| ≤
      (2*(r:ℝ)*2^κ*q)*((2:ℝ)^f)⁻¹ := by
  have hp := coeff_pos hr hq κ
  have he : |(z:ℝ)/2^f - shift r q κ f| ≤ ((2:ℝ)^f)⁻¹ := by
    rw [div_sub' (by positivity),abs_div,abs_of_pos (by positivity : (0:ℝ)<2^f),
      abs_sub_comm,mul_comm _ (shift _ _ _ _),← one_div]
    exact div_le_div_of_nonneg_right h (by positivity)
  rw [gain,div_sub' hp.ne',show coeff r q κ * (denom r (f-(2*κ+1)))⁻¹ =
    shift r q κ f by rw [shift,div_eq_mul_inv],abs_div,abs_of_pos hp,
    div_eq_mul_inv,mul_comm]
  exact mul_le_mul (inv_le_of_inv_le₀ (by positivity) (coeff_lower hr hq κ)) he
    (abs_nonneg _) (by positivity)

theorem gain_precision (hr : 0 < r) (hq : 0 < q) (hra : r ≤ 2^d) (hqb : q ≤ 2^d)
    (h : AccurateReal (shift r q (2*d) (work d)) z (work d)) :
    |gain r q (2*d) (work d) z - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹ := by
  have hr' : (r:ℝ) ≤ 2^d := by exact_mod_cast hra
  have hq' : (q:ℝ) ≤ 2^d := by exact_mod_cast hqb
  have he := gain_bound hr hq h
  rw [show work d - (2*(2*d)+1) = d by unfold work; omega] at he
  refine he.trans ?_
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' (by norm_num : (0:ℝ) ≤ 2))
      (by positivity : 0 ≤ (2:ℝ)^(2*d))) hq' (by positivity) (by positivity)) (by positivity)).trans ?_
  rw [← pow_succ',← pow_add,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold work; omega)

theorem coefficient_plan :
    ∃ Z : Request → ℤ, Fast Z ∧ Generation.Uniform parameters extent (prepare Z) ∧
      Generation.Uniform parameters extent (fun k => dagger (prepare Z k)) ∧
      ∀ (r q d : ℕ), 0 < r → 0 < q → r ≤ 2^d → q ≤ 2^d →
        |gain r q (2*d) (work d) (bankWord Z (key r q d)).toInt - (denom r d)⁻¹| ≤
          ((2:ℝ)^d)⁻¹ := by
  obtain ⟨Z,hZ,h⟩ := coefficient_machine
  refine ⟨Z,hZ,prepare_uniform hZ,prepare_inverse_uniform hZ,?_⟩
  intro r q d hr hq hr' hq'
  have ht := h (request r q d)
  simp only [request,Nat.sub_add_cancel hr,Nat.sub_add_cancel hq] at ht
  have hz : (bankWord Z (key r q d)).toInt = |Z (request r q d)| := by
    simp only [bankWord,key,extent,specification,Nat.unpair_pair]
    change (BitVec.ofNat (work ((Nat.pair (Nat.pair (r-1) (q-1)) d).unpair.2) + 3)
      (Z (request r q d)).natAbs).toInt = _
    rw [Nat.unpair_pair]
    exact bank_word (κ:=2*d) hr hq ht
  have ha : gain r q (2*d) (work d) |Z (request r q d)| =
      |gain r q (2*d) (work d) (Z (request r q d))| := by
    rw [gain,gain,abs_div,abs_div,abs_of_pos (coeff_pos hr hq _),
      abs_of_pos (by positivity : (0:ℝ) < 2^work d),Int.cast_abs]
  rw [hz,ha]
  have he := gain_precision hr hq hr' hq' ht
  have hd := (denom_ge r d)
  have hi : 0 ≤ (denom r d)⁻¹ := inv_nonneg.mpr (by linarith)
  simpa only [abs_of_nonneg hi,request] using (abs_abs_sub_abs_le_abs_sub _ _).trans he

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Margin
section

/-! # A uniform inward displacement for the whole cell, with no real comparison -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

variable {u b k q d j : ℕ} {η ε δ B t : ℝ}

variable {r : ℕ}

theorem drift_bounds {s α : ℝ} (hs : 0 ≤ s) (hm : 256*s ≤ 1)
    (ha : |α - (1+32*s)⁻¹| ≤ s) :
    0 ≤ α ∧ α ≤ 1-27*s ∧ |α-1| ≤ 33*s := by
  have hp : 0 < 1+32*s := by positivity
  have h₁ : (1+32*s)⁻¹ ≥ 1-32*s := by rw [← one_div]; exact (le_div_iff₀ hp).mpr (by nlinarith)
  have h₂ : (1+32*s)⁻¹ ≤ 1-28*s :=
    (inv_le_iff_one_le_mul₀ hp).mpr (by nlinarith)
  have h₃ : 1/2 ≤ (1+32*s)⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hp).mpr (by linarith)
  rw [abs_le] at ha
  rw [abs_le]
  exact ⟨by linarith,by linarith,by constructor <;> linarith⟩

theorem norm_safe {s α : ℝ} (hs : 0 ≤ s) (hm : 256*s ≤ 1)
    (ha : |α - (1+32*s)⁻¹| ≤ s)
    {Y Z : Mat b} (hz : ‖Z‖ ≤ 1+s) (hy : ‖Y-Z‖ ≤ 24*s)
    (hj : b*((2:ℝ)^j)⁻¹ ≤ s) :
    ‖(α • Y).map (rounded j)‖ ≤ 1 ∧ ‖(α • Y).map (rounded j) - Z‖ ≤ 100*s := by
  obtain ⟨h₀,h₁,h₂⟩ := drift_bounds hs hm ha
  have hY : ‖Y‖ ≤ 1+25*s := by linarith [norm_le_norm_sub_add Y Z]
  have h₃ := (matrix_error j (α • Y)).trans hj
  constructor
  · have hc : ‖α • Y‖ ≤ 1-s := by
      rw [norm_smul,Real.norm_of_nonneg h₀]
      exact (mul_le_mul h₁ hY (norm_nonneg _) (by linarith)).trans (by nlinarith)
    exact (norm_le_norm_sub_add _ (α • Y)).trans ((add_le_add h₃ hc).trans (by linarith))
  · have he : ‖α • Y - Y‖ ≤ 66*s := by
      rw [show α • Y - Y = (α-1) • Y by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul h₂ (show ‖Y‖ ≤ 2 by linarith) (norm_nonneg _) (by positivity)).trans
        (by linarith)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (α • Y) _).trans
      ((add_le_add h₃ ((norm_sub_le_norm_sub_add_norm_sub _ Y _).trans
        (add_le_add he hy))).trans (by linarith))

theorem grid_loss (hr : 0 < r) (d : ℕ) :
    cellError r (2^(2*d)) ≤ 12 * slack r d := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hs : Real.sqrt (2*(r:ℝ)) ≤ 2*r := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have hp : Real.sqrt (2 * Real.pi) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [Real.pi_lt_four]⟩
  have he : Grid.spacing (2^(2*d)) = Real.sqrt (2*Real.pi) * ((2:ℝ)^d)⁻¹ := by
    rw [Grid.spacing]
    push_cast
    rw [Real.sqrt_div (by positivity),mul_comm 2 d,pow_mul,Real.sqrt_sq (by positivity),div_eq_mul_inv]
  rw [cellError,he,slack]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ ((2:ℝ)^d)⁻¹))
    (by positivity) (by positivity)).trans_eq ?_
  ring

theorem round_loss (hr : 0 < r) (hb : b ≤ 2^d) (hj : 2*d ≤ j) :
    b*((2:ℝ)^j)⁻¹ ≤ slack r d := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hb' : (b:ℝ) ≤ 2^d := by exact_mod_cast hb
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity : 0 ≤ ((2:ℝ)^d)⁻¹) hr')
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right hb' (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem pulse_scale (e : Fin u ↪ Fin b) (dual : Bool) (q : ℕ) (t α : ℝ) (Y : Mat u) :
    pulse e dual t q (α • Y) = α • pulse e dual t q Y := by
  have h : extend e (signedMatrix dual Y) = signedMatrix dual (extend e Y) := by
    simpa only [one_smul] using Arithmetic.extend_signed e Y dual 1
  rw [pulse,pulse,Arithmetic.extend_signed,h,smul_comm]

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Frame
section

/-! # True coordinate cells subject only to the rounded promise -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work gain Request request bankWord key register Input output time controls_eq)
open HaarDynamics (PulseChoice chosen chosen_allowed)
open PulseCoordinate (Axis Point box block block_self box_error)
variable {g r b q d τ : ℕ} {z : ℤ}

theorem time_bound (v : BitVec (τ+2)) : |(v.toInt:ℝ)/2^τ| ≤ 2 := by
  have he : |v.toInt| ≤ (2:ℤ)^(τ+1) := abs_le.mpr ⟨BitVec.le_toInt v,BitVec.toInt_lt.le⟩
  have he' : |(v.toInt:ℝ)| ≤ (2:ℝ)^(τ+1) := by exact_mod_cast he
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^τ),div_le_iff₀ (by positivity)]
  rw [pow_succ'] at he'
  exact he'

theorem perturb {t : ℝ} (e : Fin (2*r) ↪ Fin b) (dual : Bool)
    (hq : 0 < q) (ht : |t| ≤ 2) {Y Z : Mat (2*r)}
    (h : ‖Y-Z‖ ≤ cellError r (2^(2*d))) (hr : 0 < r) :
    ‖pulse e dual t q Y - pulse e dual t q Z‖ ≤ 24 * slack r d := by
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  rw [pulse,pulse,← smul_sub,extend_sub,norm_smul,Real.norm_eq_abs,abs_div,
    abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ (q:ℝ))]
  have h₁ : |t| / q ≤ 2 := (div_le_self (abs_nonneg _) hq').trans ht
  have h₂ := (extend_le e (signedMatrix dual Y-signedMatrix dual Z)).trans
    ((signed_sub _ _ _).trans (h.trans (grid_loss hr d)))
  exact (mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)).trans (by linarith)

structure Frame (g r b q d τ : ℕ) where
  a : Fin g
  dual : Bool
  y : PulseChoice
  k : Fin (b^2+1)
  v : BitVec (τ+2)
  w : Axis g r → ZMod (2^(2*d))
  u : Point g r
  x : V k.val (2*r)
  hg : ∃ h, g = 2^h
  room : 2*r ≤ b
  hu : u ∈ box w
  hz : ‖padMatrix (Fin.castLEEmb room) ((v.toInt:ℝ) / 2^τ) q (work d+τ) k.val
    (block (chosen r hg dual y) a u)‖ ≤ 1
  hx : ‖x‖ = 1

namespace Frame
variable (D : Frame g r b q d τ)

def reg : Input r (2*d) τ := register D.a D.dual D.y D.k.val D.v D.w
def op : HaarPulse.Pulse g r := chosen r D.hg D.dual D.y
def center := block D.op D.a (PulseCoordinate.midpoint D.w)

def group : Group (2*r) b q (work d+τ) where
  e := Fin.castLEEmb D.room
  k := D.k
  dual := D.op.which && D.op.dual
  t := time D.reg
  Z := block D.op D.a D.u
  x := D.x
  hs := block_self _ _ _
  hz := D.hz
  hx := D.hx

def control (z : ℤ) := output b (work d) z D.reg

theorem control_eq (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d) (z : ℤ) :
    D.control z = pad D.group.e D.group.dual D.group.t q (work d+τ) D.group.k.val
      (gain r q (2*d) (work d) z • D.center) :=
  controls_eq D.room hr hq (by omega : 1 ≤ 2*d) D.a D.dual D.y D.k.val D.v D.w D.hg (work d) z

theorem safe (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d) (hb : b ≤ 2^d)
    (hm : 256*slack r d ≤ 1) (ha : |gain r q (2*d) (work d) z - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹) :
    D.group.Usable (D.control z) (100*slack r d) := by
  rw [D.control_eq hr hq hd,Group.Usable]
  by_cases hk : D.group.k.val = 0
  · rw [hk,decode_empty]
    exact ⟨⟨IsSelfAdjoint.zero _,by simp⟩,fun h => (Nat.not_lt_zero _ h).elim⟩
  let Y := D.center
  let G := D.group
  let α := gain r q (2*d) (work d) z
  have hα : |α - (1+32*slack r d)⁻¹| ≤ slack r d := ha.trans
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hr : (1:ℝ) ≤ r))
  have hround := round_loss hr hb (show 2*d ≤ work d + τ by unfold work; omega)
  have hn := (pulse_norm G.e G.dual (Nat.pos_of_ne_zero hk) G.hz).trans
    (add_le_add le_rfl hround)
  have hc : ‖pulse G.e G.dual G.t q Y - pulse G.e G.dual G.t q G.Z‖ ≤ 24 * slack r d :=
    perturb G.e G.dual hq (time_bound D.v)
      (box_error D.op (chosen_allowed r D.hg D.dual D.y).phase D.a D.w D.hu) hr
  have h₁ := norm_safe (by unfold slack; positivity) hm hα hn hc hround
  rw [pad,if_neg hk,pulse_scale,digital_exact h₁.1]
  have hY : IsSelfAdjoint Y := block_self _ _ _
  have hS : IsSelfAdjoint (α • pulse G.e G.dual G.t q Y) := by
    rw [IsSelfAdjoint,star_smul,star_trivial,show star (pulse G.e G.dual G.t q Y) = _
      from pulse_self G.e G.dual G.t q hY]
  exact ⟨⟨round_self hS _,h₁.1⟩,fun _ => h₁.2⟩
end Frame

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Register
section

/-! # Reversible construction, q physical uses, and clearing of the matrix register -/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work gain Request request bankWord key register Input output time controls_eq)
open HaarDynamics (PulseChoice chosen chosen_allowed)
open PulseCoordinate (Axis Point box block block_self box_error)
variable {g r b q d τ : ℕ} {z : ℤ}

open Arithmetic (stageLoad Price output_cost use_clean fed fed_cost bankLoad preparedPrice
  supply extent prepare)
open SmallCycleControl (tagged)
open BitCircuit (code)
open NandCompiler (zeros join)
open TensorCall (exactInput exactOutput)
variable {P δ : ℝ}

def Accepts (hb : 2 ≤ b) (j : ℕ) (P δ : ℝ) :=
  RoutedBoth (fun x : TensorCall.Input (b^2) b (j+3) j => exactInput hb x)
    (fun x => exactOutput hb x) P δ

def margin (r b q d : ℕ) (δ : ℝ) := q*δ + (b:ℝ)^2 * (q * (100*slack r d))

theorem packet_call (g : ℕ) (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d) (hb : 2 ≤ b)
    (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1)
    (ha : |gain r q (2*d) (work d) z - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹)
    (h : Accepts hb (work d+τ) P δ) :
    RoutedBoth (fun x : Frame g r b q d τ => x.group.src hb (x.control z))
      (fun x => x.group.dst hb (x.control z)) (q*P) (margin r b q d δ) := by
  let _ : NeZero r := ⟨hr.ne'⟩
  exact digital_call hb hq Frame.group (fun x => x.control z)
    (by unfold slack; positivity) (fun x => x.safe hr hq hd hbd hm ha) h

def src (hb : 2 ≤ b) (x : Frame g r b q d τ) :=
  tagged (code x.reg) (x.group.initial hb)
def dst (hb : 2 ≤ b) (x : Frame g r b q d τ) :=
  tagged (code x.reg) (x.group.final hb)

theorem clean (g : ℕ) (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d) (hb : 2 ≤ b)
    (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1)
    (ha : |gain r q (2*d) (work d) z - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹)
    (h : Accepts hb (work d+τ) P δ) :
    RoutedBoth (src (g:=g) (r:=r) (q:=q) (d:=d) (τ:=τ) hb) (dst hb)
      (Price r b q d τ P) (margin r b q d δ) :=
  use_clean (X:=Frame g r b q d τ) (P:=q*P) (δ:=margin r b q d δ) (output b (work d) z) (output_cost r b τ (work d) z (by omega : 1 ≤ 2*d))
    (Frame.reg (g:=g) (r:=r) (b:=b) (q:=q) (d:=d) (τ:=τ))
    (fun x => x.group.initial hb) (fun x => x.group.final hb)
    (packet_call g hr hq hd hb hbd hm ha h)

theorem feed (g : ℕ) (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d) (hb : 2 ≤ b)
    (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1) {t : ℕ} (ht : 1 ≤ t) (z : BitVec t)
    (ha : |gain r q (2*d) (work d) z.toInt - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹)
    (h : Accepts hb (work d+τ) P δ) :
    RoutedBoth (fun x : Frame g r b q d τ => tagged (code (z,x.reg)) (x.group.initial hb))
      (fun x => tagged (code (z,x.reg)) (x.group.final hb))
      (bankLoad r b (2*d) τ (work d) t + q*P + bankLoad r b (2*d) τ (work d) t)
      (margin r b q d δ) := by
  refine use_clean (X:=Frame g r b q d τ) (P:=q*P) (δ:=margin r b q d δ) (fed b (work d)) (fed_cost r b τ (work d) (by omega : 1 ≤ 2*d) ht)
    (fun x : Frame g r b q d τ => (z,x.reg))
    (fun x => x.group.initial hb) (fun x => x.group.final hb) ?_
  simpa only [fed, Frame.control, Group.src, Group.dst, packet, Group.initial, Group.final, tagged] using
    (packet_call g hr hq hd hb hbd hm ha h)

def preparedIn (t : ℕ) (hb : 2 ≤ b) (x : Frame g r b q d τ) :=
  tagged (join (zeros t) (code x.reg)) (x.group.initial hb)
def preparedOut (t : ℕ) (hb : 2 ≤ b) (x : Frame g r b q d τ) :=
  tagged (join (zeros t) (code x.reg)) (x.group.final hb)

theorem supplied (g : ℕ) (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d) (hb : 2 ≤ b)
    (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1) (Z : Request → ℤ) (k : ℕ)
    (ha : |gain r q (2*d) (work d) (bankWord Z k).toInt - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹)
    (h : Accepts hb (work d+τ) P δ) :
    RoutedBoth (preparedIn (g:=g) (r:=r) (q:=q) (d:=d) (τ:=τ) (extent k) hb)
      (preparedOut (extent k) hb) (preparedPrice r b (2*d) τ (work d) (extent k) (q*P))
      (margin r b q d δ) := by
  have hp := supply Z k (Frame.reg (g:=g) (r:=r) (b:=b) (q:=q) (d:=d) (τ:=τ))
    (fun x => x.group.initial hb)
  have hu := supply Z k (Frame.reg (g:=g) (r:=r) (b:=b) (q:=q) (d:=d) (τ:=τ))
    (fun x => x.group.final hb)
  obtain ⟨N,hx,hy,c,hc,he⟩ := feed g hr hq hd hb hbd hm (by unfold extent; omega) (bankWord Z k) ha h
  have hs : Routed (fun x : Frame g r b q d τ => tagged (code (bankWord Z k,x.reg)) (x.group.initial hb))
      (fun x => tagged (code (bankWord Z k,x.reg)) (x.group.final hb))
      (bankLoad r b (2*d) τ (work d) (extent k) + q*P + bankLoad r b (2*d) τ (work d) (extent k))
      (margin r b q d δ) :=
    ⟨N,hx,hy,c,hc,fun x => (he x).1⟩
  apply Routed.both
  have hv := (hp.close.routed.trans hs).trans hu.symm.close.routed
  rw [zero_add,add_zero] at hv
  exact hv

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Budget
section

/-! # Precision budget for a digital pulse at the closed norm boundary -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work digits bits_control work_bound)

theorem fractional {A c L : ℝ} {r b q : ℕ} (hA : 0 < A) (hc : 2 ≤ c)
    (hL : 1 ≤ L) (hL' : 6*((A+2+4*c+2)/Real.log 2 + 4) ≤ L) (hrb : 2*r ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hbe : (b:ℝ) ≤ Real.exp (c*L)) (hqe : (q:ℝ) ≤ Real.exp (c*L)) :
    let d := digits A c L
    1 ≤ d ∧ r ≤ 2^d ∧ b ≤ 2^d ∧ q ≤ 2^d ∧ 256*slack r d ≤ 1 ∧
      q*Real.exp (-(A+c+2)*L) + (b:ℝ)^2 * (q * (100*slack r d)) ≤ Real.exp (-A*L) := by
  let d := digits A c L
  obtain ⟨hd,ht,hp⟩ := bits_control hA hc hL
  have hbd : b ≤ 2^d := by exact_mod_cast hbe.trans ht
  have hqd : q ≤ 2^d := by exact_mod_cast hqe.trans ht
  refine ⟨hd,(show r ≤ b by omega).trans hbd,hbd,hqd,?_⟩
  have hbr : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  have hqr : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hb2 : 1 ≤ (b:ℝ)^2 := by nlinarith
  have hs : 0 ≤ slack r d := by unfold slack; positivity
  let cost := (b:ℝ)^2 * (q * slack r d)
  have hs' : slack r d ≤ cost :=
    (le_mul_of_one_le_left hs hqr).trans (le_mul_of_one_le_left (by positivity) hb2)
  have hx : cost ≤ Real.exp (-(A+4)*L) := by
    have hr : (r:ℝ) ≤ b := by exact_mod_cast (show r ≤ b by omega)
    refine le_trans (b:=(b:ℝ)^3 * q * ((2:ℝ)^d)⁻¹) ?_ ?_
    · unfold cost slack
      calc
        _ ≤ (b:ℝ)^2 * (q * (b * ((2:ℝ)^d)⁻¹)) := by gcongr
        _ = _ := by ring
    refine (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hbe 3) hqe
      (by positivity) (by positivity)) hp (by positivity) (by positivity)).trans ?_
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    push_cast
    linarith
  have h8 : 256 ≤ Real.exp (4 * L) := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hfrac : 0 < (A+2+4*c+2)/Real.log 2 := by positivity
    have h2 : 4 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    have h := pow_le_pow_left₀ (by norm_num) h2 4
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    exact h
  have h256 : 256 * cost ≤ Real.exp (-A*L) := by
    refine (mul_le_mul h8 hx (hs.trans hs') (by positivity)).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  have h4 : 4 ≤ Real.exp (2 * L) := by
    rw [two_mul,Real.exp_add]
    nlinarith [Real.add_one_le_exp L]
  have hcall : 4 * (q*Real.exp (-(A+c+2)*L)) ≤ Real.exp (-A*L) := by
    refine (mul_le_mul h4 (mul_le_mul_of_nonneg_right hqe (by positivity))
      (by positivity) (by positivity)).trans ?_
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith
  constructor
  · exact (mul_le_mul_of_nonneg_left hs' (by norm_num : (0:ℝ) ≤ 256)).trans
      (h256.trans (Real.exp_le_one_iff.mpr (by nlinarith)))
  · unfold cost at h256
    linarith [Real.exp_pos (-A*L)]

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Full
section

/-!
# Algorithm 7.2 at the closed promise in coordinate registers

The same bank and the same two printers work for all parameter values.
Both kinds of public input are covered. The first absorbs the constant
into the arithmetic gates. The second uses and clears a physical bank.
The tensor synthesis cost is that of the direct Fourier construction.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work digits work_bound gain Request request bankWord key Price preparedPrice
  extent prepare)
open SmallEraseTM (parameters)
open EffectiveLibraryBits (Fast)

def WithFlags {X : Type} {n : ℕ} {b : ℕ} (len : X → Fin (b^2+1))
    (v w : X → Space n) (P δ : ℝ) : Prop :=
  RoutedBoth v w P δ ∧
  ∀ (K : ℕ), RoutedBoth (guarded K len v) (guarded K len w)
      (guardedCost (K+b^2) P) δ ∧
    ∀ (I : Type) [Fintype I] (m : ℕ) (p : I → Bits m), Function.Injective p →
      RoutedBoth (branches p (guarded K len v)) (branches p (guarded K len w))
        (guardedCost (K+b^2) P) δ

theorem withFlags {X : Type} {n b : ℕ} (len : X → Fin (b^2+1))
    {v w : X → Space n} {P δ : ℝ} (hδ : 0 ≤ δ) (h : RoutedBoth v w P δ) :
    WithFlags len v w P δ := by
  refine ⟨h, fun K => ?_⟩
  have h' := guarded_use K len v w hδ h
  exact ⟨h', fun _ _ _ p hp => add_reference p hp _ _ hδ h'⟩

theorem explicit {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ Z : Request → ℤ, Fast Z ∧ Generation.Uniform parameters extent (prepare Z) ∧
      Generation.Uniform parameters extent (fun k => dagger (prepare Z k)) ∧
      ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (g r b q τ : ℕ) (L : ℝ) (hb : 2 ≤ b), 2*r ≤ b →
      0 < r → 0 < q → 1 ≤ L → 6*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) → τ ≤ digits A c L →
      let d := digits A c L
      let k := key r q d
      let P := directCharge F B s E b σ A c L
      let len := fun x : Frame g r b q d τ => x.k
      (∀ x : Frame g r b q d τ,
        x.group.Usable (x.control (bankWord Z k).toInt) (100*slack r d)) ∧
      WithFlags len (src hb) (dst hb) (Price r b q d τ P) (Real.exp (-A*L)) ∧
      WithFlags len (preparedIn (extent k) hb) (preparedOut (extent k) hb)
        (preparedPrice r b (2*d) τ (work d) (extent k) (q*P)) (Real.exp (-A*L)) := by
  obtain ⟨Z,hZ,hp,hi,hg⟩ := coefficient_plan
  obtain ⟨F,B,s,E,hF,hB,h⟩ := direct_accepts hσ hA (by linarith : 0 < c)
  refine ⟨Z,hZ,hp,hi,F,B,s,E,hF,hB,?_⟩
  intro g r b q τ L hb hrb hr hq hL hL' he hq' ht d k P len
  obtain ⟨hd,hrd,hbd,hqd,hm,hδ⟩ := fractional hA hc hL hL' hrb hb hq he hq'
  have hz := hg r q d hr hq hrd hqd
  have hu : Accepts hb (work d+τ) P (Real.exp (-(A+c+2)*L)) :=
    h b (work d+τ) L hb hL he (work_bound hA hc hL hL' ht)
  refine ⟨fun x => x.safe hr hq hd hbd hm hz,?_,?_⟩
  · exact withFlags len (Real.exp_pos _).le
      (relax (clean g hr hq hd hb hbd hm hz hu) hδ)
  · exact withFlags len (Real.exp_pos _).le
      (relax (supplied g hr hq hd hb hbd hm Z k hz hu) hδ)

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Control
section

/-! # From the analytic half-radius cutoff to the closed promise -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work)
variable {n r b q d τ : ℕ}

theorem bound_from_grid (hr : 0 < r) (hq : 0 < q) (hbd : b ≤ 2^d)
    (hm : 256*slack r d ≤ 1) (e : Fin (2*r) ↪ Fin b) {t : ℝ} (ht : |t| ≤ 1)
    {Z : Mat (2*r)} (hz : 2*‖Z‖ ≤ q) :
    ‖padMatrix e t q (work d+τ) n Z‖ ≤ 1 := by
  rw [padMatrix]
  split
  · simp
  let W := (t / q : ℝ) • extend e Z
  have hW : ‖W‖ ≤ 1/2 := by
    unfold W
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q),
      div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have h := mul_le_mul ht (extend_le e Z) (norm_nonneg _) (by norm_num)
    linarith
  have he := (matrix_error (work d+τ) W).trans
    (round_loss hr hbd (by unfold work; omega))
  exact (norm_le_norm_sub_add _ W).trans ((add_le_add he hW).trans (by linarith))

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Coordinates
section

/-! # The physical interface of the compacted word at a closed boundary -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work digits Price register time)
open HaarDynamics HaarPulse PulseCoordinate PulseCompact
open SmallCycleControl (tagged)
open BitCircuit (code)
open scoped Matrix
variable {g K n N r b q d τ : ℕ} {δ : ℝ}

abbrev Data (K g r b q d τ : ℕ) :=
  FlagInput (Frame g r b q d τ) K b (payloadWidth r b (2*d) τ)

def correct (hb : 2 ≤ b) (h : totalWidth K r b (2*d) τ ≤ N)
    (U : Circuit N) (g q : ℕ) (δ : ℝ) : Prop :=
  ∀ x : Data K g r b q d τ,
    ‖run U (ReachPad h (guarded K Frame.k (src hb) x)) -
       ReachPad h (guarded K Frame.k (dst hb) x)‖ ≤ δ

theorem actual (K : ℕ) (hb : 2 ≤ b) (D : Frame g r b q d τ) :
    guarded K Frame.k (dst hb) (.inl D) =
      inlet K D.room hb (Nat.le_of_lt_succ D.k.isLt) D.reg
        (applyTensor D.k.val D.op D.a (time D.reg) D.u D.x) := by
  unfold applyTensor tensor
  rw [word_target]
  rfl

theorem amplitude {hb : 2 ≤ b} {h : totalWidth K r b (2*d) τ ≤ N} {U : Circuit N}
    (hw : correct hb h U g q δ) (hr : 2*r ≤ b) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hn : n ≤ b^2)
    (v : BitVec (τ+2)) (z : Axis g r → ZMod (2^(2*d))) (u : Point g r) (hu : u ∈ box z)
    (hz : ‖padMatrix (Fin.castLEEmb hr) ((v.toInt:ℝ) / 2^τ) q (work d+τ) n
       (block (chosen r hg dual y) a u)‖ ≤ 1)
    (x : V n (2*r)) :
    let P := inlet K hr hb hn (register a dual y n v z)
    let T := applyTensor n (chosen r hg dual y) a ((v.toInt:ℝ) / 2^τ) u
    ‖run U (ReachPad h (P x)) - ReachPad h (P (T x))‖ ≤ ‖x‖ * δ ∧
    ‖run (dagger U) (ReachPad h (P (T x))) - ReachPad h (P x)‖ ≤ ‖x‖ * δ := by
  intro P T
  have hf : ‖run U (ReachPad h (P x)) - ReachPad h (P (T x))‖ ≤ ‖x‖ * δ := by
    refine extend_error P (P.comp T) h U δ ?_ x
    intro w hnorm
    let D : Frame g r b q d τ := ⟨a,dual,y,⟨n,by omega⟩,v,z,u,w,hg,hr,hu,hz,hnorm⟩
    have he := hw (.inl D)
    rw [actual] at he
    exact he
  refine ⟨hf,?_⟩
  rw [run_dagger,← LinearIsometryEquiv.norm_map (run U),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact hf

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Answer
section

/-! # A circuit simultaneously valid at the closed boundary and for the earlier cutoff -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work digits Price register time)
open HaarDynamics HaarPulse PulseCoordinate PulseCompact
open scoped Matrix
variable {g K n N r b q d τ : ℕ} {δ : ℝ}

theorem compatible {hb : 2 ≤ b} {h : totalWidth K r b (2*d) τ ≤ N} {U : Circuit N}
    (hw : correct hb h U g q δ) (hrb : 2*r ≤ b) (hr : 0 < r) (hq : 0 < q)
    (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1) :
    PulseCompact.works hrb hb h U g q δ := by
  rintro (D | y)
  · let x : Frame g r b q d τ := ⟨D.a,D.dual,D.y,D.k,D.v,D.w,D.u,D.x,D.hg,hrb,D.hu,
      bound_from_grid hr hq hbd hm _ D.ht D.bound,D.hx⟩
    exact hw (.inl x)
  · exact hw (.inr y)

theorem implemented {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (K g r b q τ : ℕ) (L : ℝ) (hrb : 2*r ≤ b) (hb : 2 ≤ b),
      0 < r → 0 < q → 1 ≤ L → 6*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) → τ ≤ digits A c L →
      let d := digits A c L
      ∃ N, ∃ h : totalWidth K r b (2*d) τ ≤ N, ∃ U : Circuit N,
        (U.length:ℝ) ≤ guardedCost (K+b^2)
          (Price r b q d τ (directCharge F B s E b σ A c L)) ∧
        correct hb h U g q (Real.exp (-A*L)) ∧
        PulseCompact.works hrb hb h U g q (Real.exp (-A*L)) := by
  obtain ⟨_,_,_,_,F,B,s,E,hF,hB,hu⟩ := explicit hσ hA hc
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro K g r b q τ L hrb hb hr hq hL hL' he hq' ht d
  obtain ⟨_,_,hbd,_,hm,_⟩ := fractional hA hc hL hL' hrb hb hq he hq'
  have h := (hu g r b q τ L hb hrb hr hq hL hL' he hq' ht).2.1
  obtain ⟨N,hn,_,U,hU,hstep⟩ := (h.2 K).1
  have hw : correct (d:=d) (r:=r) (K:=K) (τ:=τ) hb hn U g q (Real.exp (-A*L)) :=
    fun x => (hstep x).1
  exact ⟨N,hn,U,hU,hw,compatible hw hrb hr hq hbd hm⟩

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Quantized
section

/-! The printed dyadic number need not be the floor of the exact real duration. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseCompact.Program
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse PulseCoordinate
open scoped Classical Matrix Matrix.Norms.L2Operator
variable {K n N b g r q κ τ : ℕ} {δ t : ℝ}

def Resolution (τ : ℕ) (sample t : ℝ) : Prop :=
  |clock τ sample| ≤ 1 ∧ |clock τ sample - t| ≤ ((2:ℝ)^τ)⁻¹

theorem resolved {sample : ℝ} (hs : |sample| ≤ 1) (hf : clock τ sample = sample)
    (he : |sample-t| ≤ ((2:ℝ)^τ)⁻¹) : Resolution τ sample t := by
  unfold Resolution
  rw [hf]
  exact ⟨hs,he⟩

variable {sample : ℝ}

theorem time_tensor (p : Pulse g r) (a : Fin g) (u : Point g r) (ht : Resolution τ sample t)
    (hn : n ≤ b^2) (hz : u ∉ bad p (q/2)) (v : V n (2*r)) :
    ‖applyTensor n p a (clock τ sample) u v - applyTensor n p a t u v‖ ≤
      ‖v‖ * ((b:ℝ)^2 * (((2:ℝ)^τ)⁻¹ * (q/2))) := by
  have hU (s : ℝ) : ideal (p.which && p.dual) s (block p a u) ∈
      unitary (Matrix (Fin (2*r)) (Fin (2*r)) ℂ) := by
    apply hamiltonian_unitary
    rw [IsSelfAdjoint,star_smul,star_trivial,show star _ = _ from
      signed_self (p.which && p.dual) (show IsSelfAdjoint (block p a u) from block_self p a u)]
  have hB : ‖block p a u‖ ≤ (q:ℝ)/2 := le_of_not_gt fun e => hz ⟨a,e⟩
  have hT : ‖tensor n p a (clock τ sample) u - tensor n p a t u‖ ≤
      (b:ℝ)^2 * (((2:ℝ)^τ)⁻¹ * (q/2)) :=
    (tensor_error n (hU (clock τ sample)) (hU t)).trans
      (mul_le_mul (by exact_mod_cast hn)
        ((time_change _ _ (block_self p a u) _ _).trans
          (mul_le_mul ht.2 hB (norm_nonneg _) (by positivity)))
        (norm_nonneg _) (by positivity))
  have he := Matrix.l2_opNorm_mulVec (tensor n p a (clock τ sample) u - tensor n p a t u) v
  rw [Matrix.sub_mulVec] at he
  rw [mul_comm ‖v‖]
  exact he.trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))

open Tableaux
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

theorem real_amplitude [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hn : n ≤ b^2)
    (ht : Resolution τ sample t) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2)) (x : V n (2*r)) :
    let P := inlet K hr hb hn (register a dual y n (clockWord τ sample) z)
    let T := applyTensor n (chosen r hg dual y) a t u
    ‖run U (ReachPad h (P x)) - ReachPad h (P (T x))‖ ≤ ‖x‖ * penalty b q τ δ := by
  intro P T
  let T' := applyTensor n (chosen r hg dual y) a (clock τ sample) u
  have he : ‖run U (ReachPad h (P x)) - ReachPad h (P (T' x))‖ ≤ ‖x‖ * δ :=
    amplitude hw hg a dual y hn (clockWord τ sample) ht.1 z u hu hz x
  rw [penalty,mul_add]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ReachPad h (P (T' x))) _).trans
    (add_le_add he ?_)
  rw [← map_sub,LinearIsometry.norm_map,← map_sub]
  exact (inlet_norm K hr hb hn _ _).le.trans (time_tensor _ _ _ ht hn hz x)

theorem real_word [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hn : n ≤ b^2)
    (ht : Resolution τ sample t) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2))
    (v w : Word n (2*r) → ℂ)
    (he : w = tensor n (chosen r hg dual y) a t u *ᵥ v) :
    let P := inlet K hr hb hn (register a dual y n (clockWord τ sample) z)
    ‖run U (ReachPad h (P (WithLp.toLp 2 v))) - ReachPad h (P (WithLp.toLp 2 w))‖^2 ≤
      (∑ i, ‖v i‖^2) * (penalty b q τ δ)^2 := by
  intro P
  subst w
  have he := real_amplitude hw hg a dual y hn ht z u hu hz (WithLp.toLp 2 v)
  have hb' := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v : V n (2*r))] at hb'
  exact hb'

end FourierSchur.PulseCompact.Program

end
end

-- Digital Pulse Edge Clock Bound
section

/-! # A clock fine enough for every cell, even when the requested time is small -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work gain Request request bankWord key register Input output time controls_eq)
open HaarDynamics (PulseChoice chosen chosen_allowed)
open PulseCoordinate (Axis Point box block block_self box_error)
open PulseCompact (clockWord clock clock_bound)
variable {g r b q d τ : ℕ} {z : ℤ}

def ticks (d : ℕ) := 2*d + 4

theorem midpoint_bound (i : ZMod (2^(2*d))) : |Grid.center i| ≤ 3*(2:ℝ)^d := by
  have he : Grid.spacing (2^(2*d)) = Real.sqrt (2*Real.pi) * ((2:ℝ)^d)⁻¹ := by
    rw [Grid.spacing]
    push_cast
    rw [Real.sqrt_div (by positivity),mul_comm 2 d,pow_mul,Real.sqrt_sq (by positivity),div_eq_mul_inv]
  have hp : Real.sqrt (2 * Real.pi) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [Real.pi_lt_four]⟩
  have hj : |(Grid.signed i:ℝ)+1/2| ≤ 2^(2*d) := by
    have hi : (i.val:ℝ)+1 ≤ 2^(2*d) := by exact_mod_cast Nat.succ_le_of_lt i.val_lt
    have h : 0 ≤ (i.val:ℝ) := by positivity
    unfold Grid.signed
    split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
  rw [Grid.center,abs_mul,abs_of_pos (Grid.spacing_pos _),he]
  refine (mul_le_mul hj (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity)
    (by positivity)).trans_eq ?_
  rw [mul_comm 2 d,pow_mul]
  field_simp

theorem center_bound (hr : 0 < r) (p : HaarPulse.Pulse g r) (hp : ‖p.phase‖ ≤ 1) (a : Fin g)
    (w : Axis g r → ZMod (2^(2*d))) :
    ‖block p a (PulseCoordinate.midpoint w)‖ ≤ 24 * r * (2:ℝ)^d := by
  have hz : block p a 0 = 0 := by
    ext i j
    simp [block, PulseCoordinate.coord_forward, PulseCoordinate.forward_one, PulseCoordinate.axisEntry]
  have he := PulseCoordinate.block_dist p hp a (PulseCoordinate.midpoint w) 0
    (δ:=3*(2:ℝ)^d) (by positivity) (fun i => by simpa [PulseCoordinate.midpoint] using midpoint_bound (w i))
  rw [hz,sub_zero] at he
  have hf : ‖FockFields.normFactor r‖ ≤ 1 := by
    have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    rw [FockFields.normFactor,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by nlinarith))
  refine he.trans ?_
  push_cast
  calc
    _ ≤ (2*(r:ℝ)) * (2*(1 * (2*(3*2^d)))) := by gcongr
    _ = _ := by ring

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Clock
section

/-! # Relative error for true time from the actual floor clock and a bounded grid -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work gain Request request bankWord key register Input output time controls_eq)
open HaarDynamics (PulseChoice chosen chosen_allowed)
open PulseCoordinate (Axis Point box block block_self box_error)
open PulseCompact (clockWord clock clock_bound)
variable {g r b q d τ : ℕ} {z : ℤ}

theorem clock_cell (hr : 0 < r) (hq : 0 < q) (e : Fin (2*r) ↪ Fin b)
    (p : HaarPulse.Pulse g r) (hp : ‖p.phase‖ ≤ 1) (a : Fin g) (dual : Bool)
    {t : ℝ} (ht : |t| ≤ 1) (w : Axis g r → ZMod (2^(2*d))) {u : Point g r} (hu : u ∈ box w) :
    ‖pulse e dual (clock (ticks d) t) q (block p a (PulseCoordinate.midpoint w)) -
      pulse e dual t q (block p a u)‖ ≤ 24 * slack r d := by
  let Y := block p a (PulseCoordinate.midpoint w)
  let Z := block p a u
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hs : 0 ≤ slack r d := by unfold slack; positivity
  have hc : ‖pulse e dual (clock (ticks d) t) q Y - pulse e dual t q Y‖ ≤ 12 * slack r d := by
    rw [pulse,pulse,← sub_smul,norm_smul,Real.norm_eq_abs,← sub_div,abs_div,
      abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
    have h₁ := (div_le_self (abs_nonneg (clock (ticks d) t - t)) hq').trans
      (clock_bound _ ht).2
    have h₂ := (extend_le e (signedMatrix dual Y)).trans
      ((signed_le _ _).trans (center_bound hr p hp a w))
    refine (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)).trans ?_
    rw [ticks,pow_add,mul_comm 2 d,pow_mul,slack]
    field_simp
    linarith
  have hd : ‖pulse e dual t q Y - pulse e dual t q Z‖ ≤ 12 * slack r d := by
    rw [pulse,pulse,← smul_sub,extend_sub,norm_smul,Real.norm_eq_abs,abs_div,
      abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
    have h₁ := (div_le_self (abs_nonneg t) hq').trans ht
    have h₂ := (extend_le e (signedMatrix dual Y-signedMatrix dual Z)).trans
      ((signed_sub _ _ _).trans ((box_error p hp a w hu).trans (grid_loss hr d)))
    exact (mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)).trans (by linarith)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (pulse e dual t q Y) _).trans
    ((add_le_add hc hd).trans_eq (by ring))

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Clock Frame
section

/-! # The true time and its digital word enter the comparison separately -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work gain Request request bankWord key register Input output time controls_eq)
open HaarDynamics (PulseChoice chosen chosen_allowed)
open PulseCoordinate (Axis Point box block block_self box_error)
open PulseCompact (clockWord clock clock_bound)
variable {g r b q d τ : ℕ} {z : ℤ}

structure Timed (g r b q d : ℕ) where
  a : Fin g
  dual : Bool
  y : PulseChoice
  k : Fin (b^2+1)
  t : ℝ
  ht : |t| ≤ 1
  w : Axis g r → ZMod (2^(2*d))
  u : Point g r
  x : V k.val (2*r)
  hg : ∃ h, g = 2^h
  room : 2*r ≤ b
  hu : u ∈ box w
  hz : ‖padMatrix (Fin.castLEEmb room) t q (work d+(ticks d)) k.val
    (block (chosen r hg dual y) a u)‖ ≤ 1
  hx : ‖x‖ = 1

namespace Timed
variable (D : Timed g r b q d)

def reg : Input r (2*d) (ticks d) := register D.a D.dual D.y D.k.val (clockWord (ticks d) D.t) D.w
def op : HaarPulse.Pulse g r := chosen r D.hg D.dual D.y
def center := block D.op D.a (PulseCoordinate.midpoint D.w)

def group : Group (2*r) b q (work d+(ticks d)) where
  e := Fin.castLEEmb D.room
  k := D.k
  dual := D.op.which && D.op.dual
  t := D.t
  Z := block D.op D.a D.u
  x := D.x
  hs := block_self _ _ _
  hz := D.hz
  hx := D.hx

def control (z : ℤ) := output b (work d) z D.reg

theorem control_eq (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d) (z : ℤ) :
    D.control z = pad D.group.e D.group.dual (clock (ticks d) D.t) q (work d+(ticks d)) D.group.k.val
      (gain r q (2*d) (work d) z • D.center) :=
  controls_eq D.room hr hq (by omega : 1 ≤ 2*d) D.a D.dual D.y D.k.val (clockWord (ticks d) D.t) D.w D.hg (work d) z

theorem safe (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d) (hb : b ≤ 2^d)
    (hm : 256*slack r d ≤ 1) (ha : |gain r q (2*d) (work d) z - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹) :
    D.group.Usable (D.control z) (100*slack r d) := by
  rw [D.control_eq hr hq hd,Group.Usable]
  by_cases hk : D.group.k.val = 0
  · rw [hk,decode_empty]
    exact ⟨⟨IsSelfAdjoint.zero _,by simp⟩,fun h => (Nat.not_lt_zero _ h).elim⟩
  let Y := D.center
  let G := D.group
  let α := gain r q (2*d) (work d) z
  have hα : |α - (1+32*slack r d)⁻¹| ≤ slack r d := ha.trans
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hr : (1:ℝ) ≤ r))
  have hround := round_loss hr hb (show 2*d ≤ work d + (ticks d) by unfold work; omega)
  have hn := (pulse_norm G.e G.dual (Nat.pos_of_ne_zero hk) G.hz).trans
    (add_le_add le_rfl hround)
  have hc : ‖pulse G.e G.dual (clock (ticks d) D.t) q Y - pulse G.e G.dual G.t q G.Z‖ ≤ 24 * slack r d :=
    clock_cell hr hq G.e D.op (chosen_allowed r D.hg D.dual D.y).phase D.a G.dual D.ht D.w D.hu
  have h₁ := norm_safe (by unfold slack; positivity) hm hα hn hc hround
  rw [pad,if_neg hk,pulse_scale,digital_exact h₁.1]
  have hY : IsSelfAdjoint Y := block_self _ _ _
  have hS : IsSelfAdjoint (α • pulse G.e G.dual (clock (ticks d) D.t) q Y) := by
    rw [IsSelfAdjoint,star_smul,star_trivial,show star (pulse G.e G.dual (clock (ticks d) D.t) q Y) = _
      from pulse_self G.e G.dual (clock (ticks d) D.t) q hY]
  exact ⟨⟨round_self hS _,h₁.1⟩,fun _ => h₁.2⟩
end Timed

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Registers
section

/-! Resolution error for a coherent superposition of lengths and masks. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PulseCompact.Program
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse PulseCoordinate Tableaux Finset
open ShuffleLift (slot slot_run)
open Control (flat place)
open GridFlagAux (turn)
open TensorCall (controlled controlled_norm)
open scoped Classical Matrix
variable {k l K N b g r q κ τ m n : ℕ} {δ t : ℝ} {I : Type} [Fintype I]
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}
variable {sample : ℝ}

theorem packet_error [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hn : n ≤ K)
    (ht : Resolution τ sample t) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2))
    (v w : Word n (2*r) → ℂ)
    (he : w = if b^2 < n then v else tensor n (chosen r hg dual y) a t u *ᵥ v) :
    let R := register a dual y n (clockWord τ sample) z
    let P := packetPart hr hb hn R
    ∑ i, ‖defect U h (P v i) (P w i)‖^2 ≤ (∑ i, ‖v i‖^2) * (penalty b q τ δ)^2 := by
  intro R P
  simp only [Fintype.sum_option]
  by_cases hs : n ≤ b^2
  · rw [if_neg (not_lt.mpr hs)] at he
    simp only [P,packetPart,dif_pos hs,if_pos hs,defect,map_zero,sub_self,norm_zero,
      zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,add_zero]
    exact real_word hw hg a dual y hs ht z u hu hz v w he
  · have hlt : b^2 < n := lt_of_not_ge hs
    rw [if_pos hlt] at he
    subst w
    have hskip (c : Space (payloadWidth r b κ τ)) :=
      zero_overflow hw (⟨n,by omega⟩ : Digit (K+b^2)) hlt c
    simp only [P,packetPart,dif_neg hs,if_neg hs,defect,hskip,map_zero,sub_self,norm_zero,
      zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,add_zero]
    positivity

theorem distribute_error [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hk : k ≤ K)
    (ht : Resolution τ sample t) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2)) (x w : Distribution k l r a)
    (he : ∀ j s i, w j s i = if b^2 < s.card then x j s i else
      tensor s.card (chosen r hg dual y) a t u *ᵥ x j s i) :
    let D := distribute (k:=k) (l:=l) (a:=a) hr hb hk
      (fun n => register a dual y n (clockWord τ sample) z)
    ∑ i, ‖defect U h (D x i) (D w i)‖^2 ≤ mass x * (penalty b q τ δ)^2 := by
  intro D
  rw [mass,Fintype.sum_prod_type,sum_mul]
  apply sum_le_sum
  intro j _
  rw [Fintype.sum_sigma,sum_mul]
  apply sum_le_sum
  intro s _
  rw [Fintype.sum_prod_type,sum_mul]
  exact sum_le_sum fun i _ => packet_error hw hg a dual y (mask_le hk s) ht z u hu hz
    (x j s i) (w j s i) (he j s i)

theorem assembled_error [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hk : k ≤ K)
    (p : Index k l r a → Bits m) (hp : Function.Injective p)
    (ht : Resolution τ sample t) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2)) (x w : Distribution k l r a)
    (he : ∀ j s i, w j s i = if b^2 < s.card then x j s i else
      tensor s.card (chosen r hg dual y) a t u *ᵥ x j s i) :
    let A := assembled hr hb hk p dual y (clockWord τ sample) z
    ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m) (A x) (A w)‖^2 ≤
      mass x * (penalty b q τ δ)^2 := by
  intro A
  unfold A assembled
  rw [join_error p hp]
  exact distribute_error hw hg a dual y hk ht z u hu hz x w he

end FourierSchur.PulseCompact.Program

end
end

-- Digital Pulse Edge Clock Register
section

/-! # Reversible arithmetic on a signed clock and the genuine pulse coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work gain Request request bankWord key register Input output time controls_eq)
open HaarDynamics (PulseChoice chosen chosen_allowed)
open PulseCoordinate (Axis Point box block block_self box_error)
open PulseCompact (clockWord clock clock_bound)
variable {g r b q d τ : ℕ} {z : ℤ}

open Arithmetic (Price output_cost use_clean)
open SmallCycleControl (tagged)
open BitCircuit (code)
variable {P δ : ℝ}
theorem timed_packet (g : ℕ) (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d) (hb : 2 ≤ b)
    (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1)
    (ha : |gain r q (2*d) (work d) z - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹)
    (h : Accepts hb (work d+(ticks d)) P δ) :
    RoutedBoth (fun x : Timed g r b q d => x.group.src hb (x.control z))
      (fun x => x.group.dst hb (x.control z)) (q*P) (margin r b q d δ) := by
  let _ : NeZero r := ⟨hr.ne'⟩
  exact digital_call hb hq Timed.group (fun x => x.control z)
    (by unfold slack; positivity) (fun x => x.safe hr hq hd hbd hm ha) h

def timedSrc (hb : 2 ≤ b) (x : Timed g r b q d) :=
  tagged (code x.reg) (x.group.initial hb)
def timedDst (hb : 2 ≤ b) (x : Timed g r b q d) :=
  tagged (code x.reg) (x.group.final hb)

theorem timed_clean (g : ℕ) (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d) (hb : 2 ≤ b)
    (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1)
    (ha : |gain r q (2*d) (work d) z - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹)
    (h : Accepts hb (work d+(ticks d)) P δ) :
    RoutedBoth (timedSrc (g:=g) (r:=r) (q:=q) (d:=d) hb) (timedDst hb)
      (Price r b q d (ticks d) P) (margin r b q d δ) :=
  use_clean (X:=Timed g r b q d) (P:=q*P) (δ:=margin r b q d δ) (output b (work d) z) (output_cost r b (ticks d) (work d) z (by omega : 1 ≤ 2*d))
    (Timed.reg (g:=g) (r:=r) (b:=b) (q:=q) (d:=d))
    (fun x => x.group.initial hb) (fun x => x.group.final hb)
    (timed_packet g hr hq hd hb hbd hm ha h)

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Clock Gate
section

/-! # A gate table valid at the real duration across the entire grid -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work gain Request request bankWord key register Input output time controls_eq)
open HaarDynamics (PulseChoice chosen chosen_allowed)
open PulseCoordinate (Axis Point box block block_self box_error)
open PulseCompact (clockWord clock clock_bound)
variable {g r b q d τ : ℕ} {z : ℤ}

open PulseCompact HaarDynamics HaarPulse PulseCoordinate SmallCycleControl
open scoped Matrix
variable {K N κ n : ℕ} {t δ : ℝ}

def frac (κ τ : ℕ) := work (κ/2)+τ

structure CellWorks (hr : 2*r ≤ b) (hb : 2 ≤ b) (h : totalWidth K r b κ τ ≤ N)
    (U : Circuit N) (g q : ℕ) (δ : ℝ) : Prop where
  cell : ∀ (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    {n : ℕ} (hn : n ≤ b^2) {t : ℝ}, |t| ≤ 1 →
    ∀ (z : Axis g r → ZMod (2^κ)) (u : Point g r), u ∈ box z →
    ‖padMatrix (Fin.castLEEmb hr) t q (frac κ τ) n (block (chosen r hg dual y) a u)‖ ≤ 1 →
    ∀ (x : V n (2*r)),
                        let P := inlet K hr hb hn (register a dual y n (clockWord τ t) z)
                        let T := applyTensor n (chosen r hg dual y) a t u
                        ‖run U (ReachPad h (P x)) - ReachPad h (P (T x))‖ ≤ ‖x‖ * δ
  bypass : ∀ (j : Digit (K+b^2)), b^2 < j.val → ∀ (w : Space (payloadWidth r b κ τ)),
    run U (ReachPad h (tagged (off j) w)) = ReachPad h (tagged (off j) w)

theorem timed_actual (K : ℕ) (hb : 2 ≤ b) (D : Timed g r b q d) :
    guarded K Timed.k (timedDst hb) (.inl D) =
      inlet K D.room hb (Nat.le_of_lt_succ D.k.isLt) D.reg
        (applyTensor D.k.val D.op D.a D.t D.u D.x) := by
  unfold applyTensor tensor
  rw [word_target]
  rfl

theorem cell_gate (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K r b (2*d) (ticks d) ≤ N) (U : Circuit N)
    (he : ∀ x : FlagInput (Timed g r b q d) K b (payloadWidth r b (2*d) (ticks d)),
      ‖run U (ReachPad h (guarded K Timed.k (timedSrc hb) x)) -
        ReachPad h (guarded K Timed.k (timedDst hb) x)‖ ≤ δ) :
    CellWorks hr hb h U g q δ := by
  constructor
  · intro hg a dual y n hn t ht z u hu hz x P T
    refine extend_error P (P.comp T) h U δ ?_ x
    intro w hnorm
    simp only [frac,Nat.mul_div_cancel_left d (by decide : 0 < 2)] at hz
    let D : Timed g r b q d := ⟨a,dual,y,⟨n,by omega⟩,t,ht,z,u,w,hg,hr,hu,hz,hnorm⟩
    have hu' := he (.inl D)
    rw [timed_actual] at hu'
    exact hu'
  · intro j hj w
    let x := ReachPad h (tagged (off j) w)
    apply sub_eq_zero.mp
    by_contra hn
    have hp : 0 < ‖run U x - x‖ := norm_pos_iff.mpr hn
    obtain ⟨m,hm⟩ := exists_nat_gt (δ / ‖run U x - x‖)
    have hu := he (.inr (⟨j,hj⟩,(m:ℂ) • w))
    change ‖run U (ReachPad h (tagged (off j) ((m:ℂ) • w))) -
      ReachPad h (tagged (off j) ((m:ℂ) • w))‖ ≤ δ at hu
    unfold tagged at hu
    rw [map_smul,map_smul,map_smul,← smul_sub,norm_smul,Complex.norm_natCast] at hu
    exact not_lt_of_ge hu ((div_lt_iff₀ hp).mp hm)

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Wire
section

/-! A programmable signed time on the physical wires in both orientations. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 285000
noncomputable section
namespace FourierSchur.PulseCompact.Program
open Model DigitalPulse BitCircuit DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open MeasureTheory
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}
variable {sample : ℝ}

theorem physicalLeft [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (hk : k ≤ K)
    (ht : Resolution τ sample t) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2)) (v : States k l g r) :
    let A := wireLeft (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y sample z
    let m := width (Labels k l g r)
    ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A v) (A (branch (k:=k) (l:=l) (chosen r hg dual y) b t a u v))‖^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 := by
  intro A m
  let p := chosen r hg dual y
  let F := dataLeft (k:=k) (l:=l) p a
  have hp : p.which = false := hy
  rw [left_mass p a v]
  exact assembled_error hw hg a dual y hk _ (address_inj a) ht z u hu hz
    (F v) (F (branch (k:=k) (l:=l) p b t a u v))
    (fun j s x => guarded_read (k:=k) (l:=l) (n:=s.card) p a b t u
      (takeLeft p a s x.val j) (takeLeft_unit p hp a s x.val x.property j)
      (takeLeft_flag p hp a s x.val x.property j b) v)

theorem physicalLeft_ae [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (hk : k ≤ K)
    (ht : Resolution τ sample t) (z : Axis g r → ZMod (2^κ)) (v : W k l g r) :
    let p := chosen r hg dual y
    let T := basisMap k l g r p.momentum
    let A := wireLeft (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y sample z
    let m := width (Labels k l g r)
    ∀ᵐ u ∂volume, u ∈ box z → u ∉ bad p (q/2) →
      ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
        (A (T v u)) (A (T (guardedBlock k l p b t a v) u))‖^2 ≤
        ‖T v u‖^2 * (penalty b q τ δ)^2 := by
  intro p T A m
  filter_upwards [branch_ae (k:=k) (l:=l) p b t a v] with u he hu hz
  rw [he]
  exact physicalLeft (k:=k) (l:=l) hw hg a dual y hy hk ht z u hu hz (T v u)

theorem physicalRight [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (hk : l ≤ K)
    (ht : Resolution τ sample t) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2)) (v : States k l g r) :
    let A := wireRight (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y sample z
    let m := width (Labels l k g r)
    ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A v) (A (branch (k:=k) (l:=l) (chosen r hg dual y) b t a u v))‖^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 := by
  intro A m
  let p := chosen r hg dual y
  let F := dataRight (k:=k) (l:=l) p a
  have hp : p.which = true := hy
  rw [right_mass p a v]
  exact assembled_error hw hg a dual y hk _ (address_inj a) ht z u hu hz
    (F v) (F (branch (k:=k) (l:=l) p b t a u v))
    (fun j s x => guarded_read (k:=k) (l:=l) (n:=s.card) p a b t u
      (takeRight p a s x.val j) (takeRight_unit p hp a s x.val x.property j)
      (takeRight_flag p hp a s x.val x.property j b) v)

theorem physicalRight_ae [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (hk : l ≤ K)
    (ht : Resolution τ sample t) (z : Axis g r → ZMod (2^κ)) (v : W k l g r) :
    let p := chosen r hg dual y
    let T := basisMap k l g r p.momentum
    let A := wireRight (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y sample z
    let m := width (Labels l k g r)
    ∀ᵐ u ∂volume, u ∈ box z → u ∉ bad p (q/2) →
      ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
        (A (T v u)) (A (T (guardedBlock k l p b t a v) u))‖^2 ≤
        ‖T v u‖^2 * (penalty b q τ δ)^2 := by
  intro p T A m
  filter_upwards [branch_ae (k:=k) (l:=l) p b t a v] with u he hu hz
  rw [he]
  exact physicalRight (k:=k) (l:=l) hw hg a dual y hy hk ht z u hu hz (T v u)

end FourierSchur.PulseCompact.Program

end
end

-- Digital Pulse Edge Bad
section

/-! # Measurability of the actual rounded-matrix test at ties -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open HaarDynamics HaarPulse PulseCoordinate MeasureTheory
variable {k l K N b g r q κ τ : ℕ} {δ t : ℝ}

/-- Real and imaginary parts are rounded as in the digital pulse.
The matrix norm is tested in the mathematical analysis only. -/
def violation (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ) (t : ℝ) (a : Fin g) : Set (Point g r) :=
  {u | 1 < ‖padMatrix (Fin.castLEEmb hr) t q j 1 (block p a u)‖}

theorem measurable_numerator (j : ℕ) : Measurable (numerator j) := by
  have h (f : ℝ → ℝ) (hf : Measurable f) :
      Measurable (fun x => (round (f x * 2^j) : ℤ)) := by
    simp_rw [round_eq]
    exact ((hf.mul measurable_const).add measurable_const).floor
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (h _ measurable_id.neg).neg (h _ measurable_id)

theorem violation_measurable (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ) (t : ℝ) (a : Fin g) :
    MeasurableSet (violation hr p q j t a) := by
  let X := fun u => (t/q:ℝ) • extend (Fin.castLEEmb hr) (block p a u)
  have hx : Continuous X := by
    unfold X extend
    have h₀ : Continuous (fun _ : Point g r => inclusion (Fin.castLEEmb hr)) := continuous_const
    have h₁ : Continuous (fun _ : Point g r => (inclusion (Fin.castLEEmb hr))ᴴ) := continuous_const
    exact ((h₀.matrix_mul (block_continuous p a)).matrix_mul h₁).const_smul (t/q:ℝ)
  let F := fun (u : Point g r) (i k : Fin b) =>
    (numerator j (X u i k).re, numerator j (X u i k).im)
  have hf : Measurable F := by
    refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun k => ?_
    have he := hx.matrix_elem i k
    exact ((measurable_numerator j).comp (Complex.continuous_re.comp he).measurable).prodMk
      ((measurable_numerator j).comp (Complex.continuous_im.comp he).measurable)
  let M := fun f : Fin b → Fin b → ℤ × ℤ =>
    Matrix.of fun i k => (⟨((f i k).1:ℝ)/2^j, ((f i k).2:ℝ)/2^j⟩ : ℂ)
  have hm : Measurable (fun f => ‖M f‖) := measurable_of_countable _
  have he : violation hr p q j t a = {u | 1 < ‖M (F u)‖} := by
    ext u
    simp only [violation,Set.mem_ofPred_eq,padMatrix,if_neg (by decide : 1 ≠ (0:ℕ))]
    rfl
  rw [he]
  exact measurableSet_lt measurable_const (hm.comp hf)

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Clock Budget
section

/-! # Time precision and physical gate count for a complete table of cells -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work Price digits)
open PulseCompact

theorem clock_bound_width {A c L : ℝ} (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L)
    (hL' : 7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L) :
    ((work (digits A c L) + ticks (digits A c L) + 3:ℕ):ℝ) ≤ L^c := by
  have hu := precision_upper (by linarith : 0 < A+2) (by linarith : 0 < c) hL
  have hh : work (digits A c L) + ticks (digits A c L) + 3 ≤ 7*(digits A c L+3) := by
    unfold work ticks; omega
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 7)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hL' (by linarith : 0 ≤ L)).trans ?_
  rw [← pow_two,← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le hL hc

theorem clock_circuit {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (K g r b q : ℕ) (L : ℝ) (hrb : 2*r ≤ b) (hb : 2 ≤ b),
      0 < r → 0 < q → 1 ≤ L → 7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      let d := digits A c L
      ∃ N, ∃ h : totalWidth K r b (2*d) (ticks d) ≤ N, ∃ U : Circuit N,
        (U.length:ℝ) ≤ guardedCost (K+b^2)
          (Price r b q d (ticks d) (directCharge F B s E b σ A c L)) ∧
        CellWorks hrb hb h U g q (Real.exp (-A*L)) := by
  obtain ⟨Z,hZ,hp,hi,hg⟩ := coefficient_plan
  obtain ⟨F,B,s,E,hF,hB,h⟩ := direct_accepts hσ hA (by linarith : 0 < c)
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro K g r b q L hrb hb hr hq hL hL' he hq' d
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hu : 0 < (A+2+4*c+2)/Real.log 2 := by positivity
  obtain ⟨hd,hrd,hbd,hqd,hm,hδ⟩ := fractional hA hc hL (by linarith) hrb hb hq he hq'
  have hz := hg r q d hr hq hrd hqd
  have hw := h b (work d+ticks d) L hb hL he (clock_bound_width hA hc hL hL')
  have hc := relax (timed_clean g hr hq hd hb hbd hm hz hw) hδ
  obtain ⟨N,hn,_,U,hU,hstep⟩ := guarded_use K Timed.k _ _ (Real.exp_pos _).le hc
  exact ⟨N,hn,U,hU,cell_gate hrb hb hn U (fun x => (hstep x).1)⟩

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Integral
section

/-! Integrate the true ideal output with the printed time held fixed on every cell. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseCompact.Program
open MeasureTheory hiding average
open Model DigitalPulse BitCircuit DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}
variable {sample : ℝ}

theorem averageLeft [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (hk : k ≤ K)
    (ht : Resolution τ sample t) (v : W k l g r) :
    let p := chosen r hg dual y
    let T := basisMap k l g r p.momentum
    let A := wireLeft (k:=k) (l:=l) (κ:=κ) (τ:=τ) hr hb hk hg a dual y sample
    let m := width (Labels k l g r)
    let V := guardedBlock k l p b t a v
    ∑ z, ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A z (average (T v) z)) (A z (average (T V) z))‖^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 + 4 * ‖failed k l p (q/2) v‖^2 := by
  intro p T A m V
  let B := fun z : Axis g r → ZMod (2^κ) =>
    assemblyMap (E:=States k l g r) (k:=k) (l:=l) hr hb hk a dual y (clockWord τ sample) z
      (fun j s x => takeLeft p a s x.val j)
  have hBA (z x) : B z x = A z x := rfl
  have ha (z x) : ‖A z x‖ = ‖x‖ :=
    wireLeft_norm (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y sample z x
  have hu (z : Axis g r → ZMod (2^κ)) : ∀ᵐ u ∂volume, u ∈ cube z → u ∉ bad p (q/2) →
      ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
        (A z (T v u)) (A z (T V u))‖^2 ≤ ‖T v u‖^2 * (penalty b q τ δ)^2 := by
    filter_upwards [physicalLeft_ae (k:=k) (l:=l) hw hg a dual y hy hk ht z v] with u he hz hu
    exact he (fun i => hz i (Set.mem_univ _)) hu
  have hc := integrated_fn (M:=Axis g r) (E:=States k l g r) (L:=2^κ)
    (T v) (T V) (bad_measurable p (q/2)) (Nat.add_le_add_left h m)
    (place (turn (flat m N)) U) (penalty b q τ δ) A B hBA ha
    (guard_point_norm (k:=k) (l:=l) p a b t v) hu
  rw [T.norm_map] at hc
  exact hc

theorem averageRight [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (hk : l ≤ K)
    (ht : Resolution τ sample t) (v : W k l g r) :
    let p := chosen r hg dual y
    let T := basisMap k l g r p.momentum
    let A := wireRight (k:=k) (l:=l) (κ:=κ) (τ:=τ) hr hb hk hg a dual y sample
    let m := width (Labels l k g r)
    let V := guardedBlock k l p b t a v
    ∑ z, ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A z (average (T v) z)) (A z (average (T V) z))‖^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 + 4 * ‖failed k l p (q/2) v‖^2 := by
  intro p T A m V
  let B := fun z : Axis g r → ZMod (2^κ) =>
    assemblyMap (E:=States k l g r) (k:=l) (l:=k) hr hb hk a dual y (clockWord τ sample) z
      (fun j s x => takeRight p a s x.val j)
  have hBA (z x) : B z x = A z x := rfl
  have ha (z x) : ‖A z x‖ = ‖x‖ :=
    wireRight_norm (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y sample z x
  have hu (z : Axis g r → ZMod (2^κ)) : ∀ᵐ u ∂volume, u ∈ cube z → u ∉ bad p (q/2) →
      ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
        (A z (T v u)) (A z (T V u))‖^2 ≤ ‖T v u‖^2 * (penalty b q τ δ)^2 := by
    filter_upwards [physicalRight_ae (k:=k) (l:=l) hw hg a dual y hy hk ht z v] with u he hz hu
    exact he (fun i => hz i (Set.mem_univ _)) hu
  have hc := integrated_fn (M:=Axis g r) (E:=States k l g r) (L:=2^κ)
    (T v) (T V) (bad_measurable p (q/2)) (Nat.add_le_add_left h m)
    (place (turn (flat m N)) U) (penalty b q τ δ) A B hBA ha
    (guard_point_norm (k:=k) (l:=l) p a b t v) hu
  rw [T.norm_map] at hc
  exact hc

end FourierSchur.PulseCompact.Program

end
end

-- Pulse Slot Cost
section

/-! Group defects at a supplied clock value relative to the desired real time. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseCompact.Program
open MeasureTheory hiding average
open Model DigitalPulse BitCircuit DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}
variable {sample : ℝ}

def costLeft (hr : 2*r ≤ b) (hb : 2 ≤ b) (h : totalWidth K r b κ τ ≤ N)
    (U : Circuit N) (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool)
    (y : PulseChoice) (hk : k ≤ K) (sample t : ℝ) (v : W k l g r) : ℝ :=
  let p := chosen r hg dual y
  let T := basisMap k l g r p.momentum
  let A := wireLeft (k:=k) (l:=l) (κ:=κ) (τ:=τ) hr hb hk hg a dual y sample
  let m := width (Labels k l g r)
  let V := guardedBlock k l p b t a v
  ‖defect (beside (gridBits g r κ) (beside m U))
    (Nat.add_le_add_left (Nat.add_le_add_left h m) (gridBits g r κ))
    (allCells (fun z => A z (average (T v) z))) (allCells (fun z => A z (average (T V) z)))‖

theorem costLeft_bound [NeZero r] (hw : works hr hb h U g q δ)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (hy : y.1 = false) (hk : k ≤ K) (ht : Resolution τ sample t) (v : W k l g r) :
    (costLeft (k:=k) (l:=l) hr hb h U hg a dual y hk sample t v)^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 + 4 * ‖failed k l (chosen r hg dual y) (q/2) v‖^2 := by
  unfold costLeft
  refine (allCells_error _ _ _ (Nat.add_le_add_left h (width (Labels k l g r)))).trans_le ?_
  exact averageLeft (k:=k) (l:=l) hw hg a dual y hy hk ht v

def costRight (hr : 2*r ≤ b) (hb : 2 ≤ b) (h : totalWidth K r b κ τ ≤ N)
    (U : Circuit N) (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool)
    (y : PulseChoice) (hk : l ≤ K) (sample t : ℝ) (v : W k l g r) : ℝ :=
  let p := chosen r hg dual y
  let T := basisMap k l g r p.momentum
  let A := wireRight (k:=k) (l:=l) (κ:=κ) (τ:=τ) hr hb hk hg a dual y sample
  let m := width (Labels l k g r)
  let V := guardedBlock k l p b t a v
  ‖defect (beside (gridBits g r κ) (beside m U))
    (Nat.add_le_add_left (Nat.add_le_add_left h m) (gridBits g r κ))
    (allCells (fun z => A z (average (T v) z))) (allCells (fun z => A z (average (T V) z)))‖

theorem costRight_bound [NeZero r] (hw : works hr hb h U g q δ)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (hy : y.1 = true) (hk : l ≤ K) (ht : Resolution τ sample t) (v : W k l g r) :
    (costRight (k:=k) (l:=l) hr hb h U hg a dual y hk sample t v)^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 + 4 * ‖failed k l (chosen r hg dual y) (q/2) v‖^2 := by
  unfold costRight
  refine (allCells_error _ _ _ (Nat.add_le_add_left h (width (Labels l k g r)))).trans_le ?_
  exact averageRight (k:=k) (l:=l) hw hg a dual y hy hk ht v

def groupCost (hr : 2*r ≤ b) (hb : 2 ≤ b) (h : totalWidth K r b κ τ ≤ N)
    (U : Circuit N) (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool)
    (y : PulseChoice) (hk : k ≤ K) (hl : l ≤ K) (sample t : ℝ) (v : W k l g r) : ℝ :=
  if y.1 then costRight (k:=k) (l:=l) hr hb h U hg a dual y hl sample t v
  else costLeft (k:=k) (l:=l) hr hb h U hg a dual y hk sample t v

theorem groupCost_bound [NeZero r] (hw : works hr hb h U g q δ)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (hk : k ≤ K) (hl : l ≤ K) (ht : Resolution τ sample t) (v : W k l g r) :
    (groupCost hr hb h U hg a dual y hk hl sample t v)^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 + 4 * ‖failed k l (chosen r hg dual y) (q/2) v‖^2 := by
  unfold groupCost
  cases hy : y.1
  · exact costLeft_bound (k:=k) (l:=l) hw hg a dual y hy hk ht v
  · exact costRight_bound (k:=k) (l:=l) hw hg a dual y hy hl ht v

end FourierSchur.PulseCompact.Program

end
end

-- Digital Pulse Edge Clock Packet
section

/-! # The physical error for one length, charging only a nonempty failing group -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact Model BitCircuit Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open MeasureTheory hiding average
open Finset Tableaux
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ m n : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

def lossPart (hr : 2*r ≤ b) (op : Pulse g r) (q j : ℕ) (t : ℝ) (a : Fin g) (u : Point g r)
    (v : Word n (2*r) → ℂ) : Word n (2*r) → ℂ :=
  if u ∈ violation hr op q j t a then if 0 < n then v else 0 else 0

theorem actual_word [NeZero r] (hw : CellWorks hr hb h U g q δ)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice) (hn : n ≤ b^2)
    (ht : |t| ≤ 1) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (v w : Word n (2*r) → ℂ) (he : w = tensor n (chosen r hg dual y) a t u *ᵥ v) :
    let P := inlet K hr hb hn (register a dual y n (clockWord τ t) z)
    let l := lossPart hr (chosen r hg dual y) q (frac κ τ) t a u v
    ‖run U (ReachPad h (P (WithLp.toLp 2 v))) - ReachPad h (P (WithLp.toLp 2 w))‖^2 ≤
      (∑ i, ‖v i‖^2) * δ^2 + 4*(∑ i, ‖l i‖^2) := by
  intro P l
  let op := chosen r hg dual y
  by_cases hf : u ∈ violation hr op q (frac κ τ) t a ∧ 0 < n
  · have hl : l = v := by unfold l; rw [lossPart,if_pos hf.1,if_pos hf.2]
    have hnorm : ‖(WithLp.toLp 2 w : V n (2*r))‖ = ‖(WithLp.toLp 2 v : V n (2*r))‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,he]
      exact Shears.unitary_norm_sq (tensor_unitary n op a t u) v
    unfold P
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    rw [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,LinearIsometry.norm_map,
      inlet_norm,inlet_norm,hnorm,← two_mul,mul_pow,EuclideanSpace.norm_sq_eq,hl]
    exact (show (2:ℝ)^2 * (∑ i, ‖v i‖^2) = 4 * ∑ i, ‖v i‖^2 by ring).le.trans
      (le_add_of_nonneg_left (by positivity))
  have hz : ‖padMatrix (Fin.castLEEmb hr) t q (frac κ τ) n (block op a u)‖ ≤ 1 := by
    by_cases hn : n = 0
    · simp [padMatrix,hn]
    have hne : u ∉ violation hr op q (frac κ τ) t a := fun hu => hf ⟨hu,Nat.pos_of_ne_zero hn⟩
    have hv : ‖padMatrix (Fin.castLEEmb hr) t q (frac κ τ) 1 (block op a u)‖ ≤ 1 :=
      le_of_not_gt hne
    simpa only [padMatrix,if_neg hn,if_neg (by decide : 1 ≠ (0:ℕ))] using hv
  subst w
  have ha := hw.cell hg a dual y hn ht z u hu hz (WithLp.toLp 2 v)
  have hb' := pow_le_pow_left₀ (norm_nonneg _) ha 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v : V n (2*r))] at hb'
  exact hb'.trans (le_add_of_nonneg_right (by positivity))

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Achieved
section

/-! Uniform group bound along the ideal trajectory for every correctly rounded time word. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseCompact.Program
open Model DigitalPulse BitCircuit DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ L c D h : ℕ} {A a C : ℝ}

universe u

def achieved (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D))
    (hrb : 2*r ≤ b) (hb : 2 ≤ b) (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N)
    (A C : ℝ) : Prop :=
  ∀ {I : Type u} {k l h : ℕ} (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ),
    (letI : NeZero (g*r) := chosen_nonzero hg hr
     dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) →
    h ≤ cap L c → k ≤ g*r*r → l ≤ g*r*r → HasSum (fun i => ‖x i‖^2) 1 →
    (∀ i < h, |t i| ≤ duration L c) →
    ∀ (y : PulseChoice) (j : Fin g) (sample u : ℝ) (as : List (Fin g)) (hk : k ≤ K) (hl : l ≤ K),
    Resolution τ sample u →
    let op := chosen r (chosen_count hg) dual
    let V := groupProduct (guardedBlock k l (op y) b u) as
    let f := groupCost hrb hb hw U (chosen_count hg) j dual y hk hl sample u
    let e := fun i => ∑ z, (f (V (pulseState (k:=k) (l:=l) (g:=g) (r:=r)
      dual dist (x i) (op ∘ p) t h z)))^2
    Summable e ∧ Real.sqrt (∑' i, e i) ≤ Real.exp (-A*L)

theorem achieve [NeZero r] (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (hA' : Real.exp (A+1+4*(a+1)) ≤ L)
    (hw : totalWidth K r (capacity r L c) κ (digits (A+1) (a+degree c+2) L) ≤ N)
    {U : Circuit N} (hu : works (capacity_room r hL c) (capacity_two hL c) hw U g
      (repeats L (degree c)) (Real.exp (-(A+1)*L))) :
    achieved.{u} hg hr (capacity_room r hL c) (capacity_two hL c) hw U A C := by
  intro I k l h dual dist x p t hd hh hk hl' hx ht y j sample u as h₁ h₂ hu'
  refine apply_schedule (k:=k) (l:=l) (A:=A) (h:=h) hg hr dual dist x p t hL ha hl hD hC
    hd hh hk hl' hx ht y hA' (capacity r L c) u as _
    (penalty_nonneg _ _ _ (Real.exp_pos _).le)
    (group_accuracy (A:=A+1) (by linarith) ha hL hg hr hD)
    (groupCost (capacity_room r hL c) (capacity_two hL c) hw U (chosen_count hg) j dual y h₁ h₂ sample u) ?_
  intro v
  have e := groupCost_bound hu (chosen_count hg) j dual y h₁ h₂ hu' v
  rw [cutoff_exact] at e
  exact e

end FourierSchur.PulseCompact.Program

end
end

-- Digital Pulse Edge Sector
section

/-! # Orthogonal sum over all masks, including the empty and overflow cases -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact Model BitCircuit Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open MeasureTheory hiding average
open Finset Tableaux
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ m n : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

theorem timed_packet_error [NeZero r] (hw : CellWorks hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hn : n ≤ K)
    (ht : |t| ≤ 1) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (v w : Word n (2*r) → ℂ)
    (he : w = if b^2 < n then v else tensor n (chosen r hg dual y) a t u *ᵥ v) :
    let R := register a dual y n (clockWord τ t) z
    let P := packetPart hr hb hn R
    let l := lossPart hr (chosen r hg dual y) q (frac κ τ) t a u v
    ∑ i, ‖defect U h (P v i) (P w i)‖^2 ≤ (∑ i, ‖v i‖^2) * δ^2 + 4*(∑ i, ‖l i‖^2) := by
  intro R P l
  simp only [Fintype.sum_option]
  by_cases hs : n ≤ b^2
  · rw [if_neg (not_lt.mpr hs)] at he
    simp only [P,packetPart,dif_pos hs,if_pos hs,defect,map_zero,sub_self,norm_zero,
      zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,add_zero]
    exact actual_word hw hg a dual y hs ht z u hu v w he
  · have hlt : b^2 < n := lt_of_not_ge hs
    rw [if_pos hlt] at he
    subst w
    have hskip (c : Space (payloadWidth r b κ τ)) :=
      hw.bypass (⟨n,by omega⟩ : SmallCycleControl.Digit (K+b^2)) hlt c
    simp only [P,packetPart,dif_neg hs,if_neg hs,defect,hskip,map_zero,sub_self,norm_zero,
      zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,add_zero]
    positivity

def distributionLoss {a : Fin g} (hr : 2*r ≤ b) (op : Pulse g r) (q j : ℕ) (t : ℝ)
    (u : Point g r) (x : Distribution k l r a) : Distribution k l r a :=
  fun y s i => lossPart hr op q j t a u (x y s i)

theorem timed_distribute_error [NeZero r] (hw : CellWorks hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hk : k ≤ K)
    (ht : |t| ≤ 1) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (x w : Distribution k l r a)
    (he : ∀ j s i, w j s i = if b^2 < s.card then x j s i else
      tensor s.card (chosen r hg dual y) a t u *ᵥ x j s i) :
    let D := distribute (k:=k) (l:=l) (a:=a) hr hb hk
      (fun n => register a dual y n (clockWord τ t) z)
    ∑ i, ‖defect U h (D x i) (D w i)‖^2 ≤ PulseCompact.mass x * δ^2 +
      4 * PulseCompact.mass (distributionLoss hr (chosen r hg dual y) q (frac κ τ) t u x) := by
  intro D
  rw [PulseCompact.mass,PulseCompact.mass,Fintype.sum_prod_type,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [Fintype.sum_sigma,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro s _
  rw [Fintype.sum_prod_type,sum_mul,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => timed_packet_error hw hg a dual y (mask_le hk s) ht z u hu
    (x j s i) (w j s i) (he j s i)

theorem timed_assembled_error [NeZero r] (hw : CellWorks hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hk : k ≤ K)
    (p : Index k l r a → Bits m) (hp : Function.Injective p)
    (ht : |t| ≤ 1) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (x w : Distribution k l r a)
    (he : ∀ j s i, w j s i = if b^2 < s.card then x j s i else
      tensor s.card (chosen r hg dual y) a t u *ᵥ x j s i) :
    let A := assembled hr hb hk p dual y (clockWord τ t) z
    ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m) (A x) (A w)‖^2 ≤
      PulseCompact.mass x * δ^2 +
        4 * PulseCompact.mass (distributionLoss hr (chosen r hg dual y) q (frac κ τ) t u x) := by
  intro A
  unfold A assembled
  rw [join_error p hp]
  exact timed_distribute_error hw hg a dual y hk ht z u hu x w he

end FourierSchur.DigitalPulse.Edge

end
end
