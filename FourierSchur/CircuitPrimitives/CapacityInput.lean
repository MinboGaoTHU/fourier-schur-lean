import FourierSchur.Fourier.RestrictedTransform
import FourierSchur.Fourier.CosetCircuits
import FourierSchur.SchurTransform.TrimmingCircuit
import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.Arithmetic.ModularOperations
import FourierSchur.ExteriorPowers.MomentEstimates
import Mathlib.Order.Interval.Finset.Fin
import FourierSchur.CircuitPrimitives.DyadicFlag
import FourierSchur.CircuitPrimitives.SmallAmplify
import FourierSchur.Discretization.GridGroverInput
import FourierSchur.Arithmetic.FisherSampling
import FourierSchur.CircuitPrimitives.ElementarySeries
import FourierSchur.CircuitPrimitives.ShearGatesDigits
import FourierSchur.Interactions.CommutatorIdentity
import FourierSchur.RepresentationTheory.ExteriorRepresentation

-- Capacity Input
section

/-! A.5. The second address for each payload is computed from the
position and length, so no precomputed routes or additional address
fields are needed on input. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.Capacity FourierSchur.CapacityOrder FourierSchur.CapacityCircuit
open FourierSchur.CapacityRouting FourierSchur.RoutingRecord FourierSchur.PrefixCircuit
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingNetwork
open FourierSchur.PhysicalRouting
namespace FourierSchur.CapacityInput

variable {m b : ℕ}

abbrev Record (m b : ℕ) := Index m × Index m × Index m × Word b

def trim (r : Carrier m b) : Record m b := (r.1.1,r.1.2.1,r.1.2.2.1,r.2)

def input (x : Layout m b) (i : Fin m) := trim (packed x i)

def limit (m : ℕ) (s : BitVec (bits m)) : Index m :=
  if h : s.toNat ≤ 2*m then ⟨s.toNat,by omega⟩ else 0

theorem limit_cost (m : ℕ) : HasCost (limit m) (7*bits m+9) := by
  let top : Index m := ⟨2*m,by omega⟩
  let max : BitVec (bits m) := toBits top
  have flag := (unsigned (bits m)).comp
    ((HasCost.id (BitVec (bits m))).pair (HasCost.const _ max))
  have h := (select _).comp (flag.pair ((HasCost.const _ (0 : BitVec (bits m))).pair
    (HasCost.id _)))
  obtain ⟨u,hu,p,hp⟩ := h
  refine ⟨u,by rw [width_bitvec] at hu; omega,p,fun s => ?_⟩
  unfold bits at *
  have e : (if max.ult s then (0 : BitVec (bits m)) else s) = toBits (limit m s) := by
    apply BitVec.eq_of_toNat_eq
    refine Eq.trans ?_ (toBits_val (limit m s)).symm
    unfold limit bits
    rw [BitVec.ult_eq_decide,show max.toNat = 2*m from toBits_val top]
    by_cases ht : s.toNat ≤ 2*m
    · simp [ht,not_lt.mpr ht]
    · simp [ht,lt_of_not_ge ht]
  exact (hp s).trans (congrArg (fun v => code v) e)

def auxiliary (n p : Index m) := limit m (toBits n + toBits p)

theorem auxiliary_cost (m : ℕ) :
    HasCost (fun z : Index m × Index m => auxiliary z.1 z.2) (13*bits m+11) := by
  have convert : HasCost (fun i : Index m => toBits i) 0 :=
    HasCost.rewire (fun i => i) (fun _ => rfl)
  have a := convert.comp (HasCost.fst (Index m) (Index m))
  have p := convert.comp (HasCost.snd (Index m) (Index m))
  exact ((limit_cost m).comp ((ripple (bits m)).comp (a.pair p))).mono (by omega)

theorem auxiliary_eq (n p : ℕ) (h : n+p ≤ 2*m) :
    auxiliary (idx m n) (idx m p) = idx m (n+p) := by
  have e : (toBits (idx m n) + toBits (idx m p)).toNat = n+p := by
    rw [BitVec.toNat_add,toBits_val,toBits_val,idx_val n (by omega),idx_val p (by omega)]
    exact Nat.mod_eq_of_lt ((show n+p < 2*m+1 by omega).trans_le (Nat.le_pow_clog (by decide) _))
  unfold auxiliary limit bits
  rw [dif_pos (e.le.trans h)]
  exact Fin.ext (e.trans (idx_val _ h).symm)

def expand (z : Record m b) : Carrier m b :=
  ((z.1,z.2.1,z.2.2.1,auxiliary z.2.1 z.2.2.1),z.2.2.2)

theorem expand_cost (m b : ℕ) :
    HasCost (fun z : Record m b => expand z) (13*bits m+11) := by
  have t := HasCost.snd (Index m) (Index m × Index m × Word b)
  have i := HasCost.fst (Index m) (Index m × Index m × Word b)
  have n := (HasCost.fst _ _).comp t
  have p := (HasCost.fst _ _).comp ((HasCost.snd _ _).comp t)
  have v := (HasCost.snd _ _).comp ((HasCost.snd _ _).comp t)
  have a := (auxiliary_cost m).comp (n.pair p)
  exact ((i.pair (n.pair (p.pair a))).pair v).mono (by omega)

theorem expand_input (x : Layout m b) (i : Fin m) : expand (input x i) = packed x i := by
  unfold input
  by_cases h : i ∈ Set.range x.addr
  · obtain ⟨⟨j,p⟩,he⟩ := h
    subst i
    rw [packed_entry]
    have hn := length_le x j
    simp only [expand,trim,entry,auxiliary_eq _ _ (show x.len j+p.val ≤ 2*m by omega)]
  · rw [packed_blank x i h]
    have e : auxiliary (0 : Index m) 0 = 0 := auxiliary_eq 0 0 (Nat.zero_le _)
    simp [trim,blank,expand,e]

theorem prepare (m b : ℕ) :
    From (input (m := m) (b := b)) packed (m*(13*bits m+11)) := by
  apply From.tab
  intro i
  have h := ((From.self (input (m := m) (b := b))).get i).map (expand_cost m b)
  simp only [expand_input,Nat.zero_add] at h
  exact h

theorem unprepare (m b : ℕ) : From (packed (m := m) (b := b)) input 0 := by
  apply From.wires
  intro i
  have h := (From.self (packed (m := m) (b := b))).get i
  exact h.fst.fst.pair (h.fst.snd.fst.pair (h.fst.snd.snd.fst.pair h.snd))

theorem overhead (m b : ℕ) (hm : 0 < m) :
    192*(m*(13*bits m+11)) ≤ 10000*m*(b+Nat.clog 2 (2*m))*(Nat.clog 2 (2*m))^3 := by
  let L := Nat.clog 2 (2*m)
  have hL : 1 ≤ L := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hw : bits m ≤ L+1 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_succ]
    have hp : 2*m ≤ 2^L := Nat.le_pow_clog (by decide) _
    omega
  have h : 192*(13*bits m+11) ≤ 10000*(b+L) := by omega
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (show 0 < L^3 from pow_pos hL _))
  rw [mul_left_comm, mul_assoc, mul_left_comm 10000]
  exact Nat.mul_le_mul_left _ h

/-- Complete forward and reverse circuits for packed arrays of records
(list name, length, position, payload). All list lengths and payloads may
be in coherent superposition, with a single layout-independent gate bound. -/
theorem physical (m b : ℕ) (hm : 0 < m) :
    Reversible (input (m := m) (b := b)) routing
      (1010000*m*(b+Nat.clog 2 (2*m))*(Nat.clog 2 (2*m))^3) := by
  refine realize ((prepare m b).trans (route_cost m b))
    ((restore m b).trans (unprepare m b)) _ ?_
  simp only [width_function,width_product,Fintype.card_fin,word_width,token_width]
  change _ + m*(bits m+(bits m+(bits m+b))) +
    (m*(bits m+(bits m+(bits m+bits m)))+scales m*(N m*(1+2*bits m+b)+Q m*1)) ≤ _
  rw [Nat.mul_one (Q m)]
  have h := CapacityCost.size_bound m b hm
  unfold CapacityCost.bound at h
  nlinarith only [h,overhead m b hm,Nat.zero_le (m*bits m)]

end FourierSchur.CapacityInput

end
end

-- Query Capacity Requests
section

/-! # Lemma 6.1. Capacities of the individual calls to Proposition 7.1

The list enumerates a static rectangular bank of slots for each alphabet
size. Slots beyond the occupied prefix have no live letters.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCapacity
open Finset
variable {M K j : ℕ} {sizes : Finset ℕ}

def requests (M : ℕ) (sizes : Finset ℕ) : List (ℕ × ℕ) :=
  sizes.toList.flatMap fun j =>
    (buckets M).toList.flatMap fun K => List.replicate (4*M/K) (K,j)

theorem requests_mem (h : (K,j) ∈ requests M sizes) : K ∈ buckets M ∧ j ∈ sizes := by
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,he⟩ := List.mem_replicate.mp h
  have hk : K = b := congrArg Prod.fst he
  have hj : j = a := congrArg Prod.snd he
  exact ⟨hk.symm ▸ mem_toList.mp hb,hj.symm ▸ mem_toList.mp ha⟩

theorem flat_sum {β γ : Type*} (xs : List β) (f : β → List γ) (g : γ → ℕ) :
    ((xs.flatMap f).map g).sum = (xs.map fun i => ((f i).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem requests_sum (M : ℕ) (sizes : Finset ℕ) (f : ℕ × ℕ → ℕ) :
    ((requests M sizes).map f).sum =
      ∑ j ∈ sizes, ∑ K ∈ buckets M, 4*M/K*f (K,j) := by
  rw [requests,flat_sum,sum_map_toList]
  apply sum_congr rfl
  intro i _
  rw [flat_sum,sum_map_toList]
  apply sum_congr rfl
  intro k _
  rw [List.map_replicate,List.sum_replicate,smul_eq_mul]

theorem requests_bill (M : ℕ) {sizes : Finset ℕ} (hs : sizes.card ≤ 2) :
    ((requests M sizes).map Prod.fst).sum ≤ 2*((Nat.clog 2 M+1)*(4*M)) := by
  rw [requests_sum]
  exact bill_two M hs

theorem requests_count (hK : K ∈ buckets M) (hj : j ∈ sizes) :
    ((requests M sizes).map fun z => if z = (K,j) then 1 else 0).sum = 4*M/K := by
  rw [requests_sum,sum_eq_single_of_mem j hj]
  · simp [hK]
  · intro a _ h
    simp [h]

theorem requests_positive (hM : 0 < M) (hs : ∀ j ∈ sizes, 0 < j) (h : (K,j) ∈ requests M sizes) :
    0 < K ∧ K ≤ M ∧ 0 < j := by
  obtain ⟨hk,hj⟩ := requests_mem h
  exact ⟨bucket_pos hM hk,(bucket_spec hk).1,hs j hj⟩

end FourierSchur.QueryCapacity

end
end

-- Refine Sort Final
section

/-! # Algorithm 4.2, final strip sorting and its inverse

A key is always routed together with the address of its cell. Therefore
the cell addresses restore the source even when several keys coincide.
-/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace FourierSchur.RefineSort
open RefineCode BitCircuit RoutingCircuit
open GateBounds (bits)
open RoutingRecord (asLex lex_compare)
variable {n d h : ℕ} {X : Type}

theorem inverse (l : X → Label n d) (q : X → Keys n h) :
    From (fun x => (data (l x),q x ∘ order (sites (l x)) (q x),
        Prod.fst ∘ data (l x) ∘ order (sites (l x)) (q x)))
      (fun x => (data (l x),q x)) (cost n d h (h+2*bits n)) := by
  have u := From.self (dst l q)
  let p := fun x => q x ∘ order (sites (l x)) (q x)
  have hk : From (dst l q) q (cost n d h (h+2*bits n)) := by
    by_cases hn : 2 ≤ n
    case neg =>
      have he : q = p := by
        funext x i
        exact congrArg (q x) (Fin.ext (by omega))
      have hs : From (dst l q) p 0 := u.snd.fst
      rw [← he] at hs
      exact hs.weaken (Nat.zero_le _)
    let _ : NeZero n := ⟨by omega⟩
    let a := fun x i => toLex (cells (l x) (q x) i)
    have hc : From (dst l q) a 0 :=
      From.wires (fun i => (u.snd.snd.get i).map (asLex _ _))
    have hr := pass (show 0 < n by omega) (lex_compare (fin_compare n) (fin_compare n)) a p
    have he : (fun x => p x ∘ Tuple.sort (a x)) = q := by
      funext x i
      simp only [a,p,Function.comp_apply,restore,Equiv.apply_symm_apply]
    rw [he] at hr
    refine (prepend (u.snd.fst.pair hc) hr).weaken ?_
    refine (addr_bill hn d h (width (Fin (2^h)))).trans ?_
    have e : width (Fin (2^h)) = h := Nat.clog_pow 2 _ (by decide)
    rw [e]
    unfold cost
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  exact retain u.fst hk

end FourierSchur.RefineSort

end
end

-- Coset Code
section

/-! Physical encodings for the coset embedding and multiset shuffles. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.CosetCode
open BitCircuit Coset NandCompiler Model

abbrev w (k : ℕ) := Nat.clog 2 k
abbrev n (k d : ℕ) := width (Word k (Fin d))
abbrev m (k : ℕ) := width (Fisher.Vec (w k))
abbrev Addr (k : ℕ) := Fin (2^w k)
abbrev Letters (k d : ℕ) := Word k (Fin d)

variable {k d : ℕ}

theorem cap (k : ℕ) : k ≤ 2^w k := Nat.le_pow_clog (by decide) _

def address (i : Fin k) : Addr k := Fin.castLE (cap k) i

def images (g : Perm k) : Fisher.Vec (w k) := fun i =>
  if h : i.val < k then address (g ⟨i.val,h⟩) else i

theorem images_address (g : Perm k) (i : Fin k) :
    images g (address i) = address (g i) := by
  simp [images,address]

theorem images_mul (g h : Perm k) : images (g*h) = images g ∘ images h := by
  funext i
  by_cases hi : i.val < k
  · have he : i = address (k := k) ⟨i.val,hi⟩ := rfl
    rw [he,Function.comp_apply,images_address,images_address,images_address]
    rfl
  · simp [images,hi]

theorem images_one (k : ℕ) : images (1 : Perm k) = id := by
  funext i
  unfold images
  split <;> rfl

def imagePerm (g : Perm k) : Equiv.Perm (Addr k) where
  toFun := images g
  invFun := images g⁻¹
  left_inv i := by
    change (images g⁻¹ ∘ images g) i = _
    rw [← images_mul,inv_mul_cancel,images_one]
    rfl
  right_inv i := by
    change (images g ∘ images g⁻¹) i = _
    rw [← images_mul,mul_inv_cancel,images_one]
    rfl

theorem images_injective (k : ℕ) : Function.Injective (images (k := k)) := by
  intro g h e
  ext i
  have h' := congrFun e (address i)
  rw [images_address,images_address] at h'
  exact congrArg (@Fin.val (2^w k)) h'

def inCode (u : ℕ) (x : Letters k d) :=
  join (join (code x) (zeros (m k))) (zeros u)

def outCode (u : ℕ) (μ : Sorted k (Fin d)) (g : Perm k) :=
  join (join (code μ.val) (code (images g))) (zeros u)

def sortCost (k d : ℕ) := 1000000*k*(w d+w k+1)*(w k+1)^2

end FourierSchur.CosetCode

end
end

-- Fisher States
section

/-!
# Lemma 4.3. Boundary labels and normalized target states

The source needs only the list starts. Every other physical wire starts
at zero. The target has an absolute image at each address, the original
list starts and all-zero work registers.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord (Word)
open FourierSchur.BitCircuit FourierSchur.NandCompiler FourierSchur.Model
namespace FourierSchur.Fisher
open scoped InnerProductSpace Classical ComplexConjugate

variable {w m n u : ℕ}

abbrev Labels (w : ℕ) := {s : Vec w // Boundaries s}
abbrev wires (w m u : ℕ) := width (Vec w × Vec w)+width (Bundle w m)+u

def xorSelected (z x : Bits n) (s : Finset (Fin n)) : Bits n :=
  fun i => if i ∈ s then x i ^^ z i else x i

theorem xor_partial (z : Bits n) (s : Finset (Fin n)) :
    ∃ c : Circuit n, c.length ≤ s.card ∧
      ∀ x, run c (ket x) = ket (xorSelected z x s) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp,fun x => by
      change ket x = _
      apply congrArg ket
      funext i
      simp [xorSelected]⟩
  | @insert i s hi ih =>
    obtain ⟨c,hc,h⟩ := ih
    cases hz : z i with
    | false =>
      refine ⟨c,by rw [Finset.card_insert_of_notMem hi]; omega,?_⟩
      intro x
      rw [h]
      apply congrArg ket
      funext j
      by_cases hj : j = i
      · subst j
        simp [xorSelected,hz,hi]
      simp [xorSelected,hj]
    | true =>
      obtain ⟨d,hd,e⟩ := (Bennett.physical_library n).x i
      refine ⟨c ++ d,by rw [List.length_append,Finset.card_insert_of_notMem hi]; omega,?_⟩
      intro x
      rw [run_append,h,e]
      apply congrArg ket
      funext j
      by_cases hj : j = i
      · subst j
        simp [xorSelected,hz,hi]
      simp [xorSelected,hj]

def basisBits (m u : ℕ) (s : Vec w) (v : Bits (width (Vec w))) : Bits (wires w m u) :=
  join (join (Fin.append (code s) v) (zeros (width (Bundle w m)))) (zeros u)

def source (m u : ℕ) (s : Labels w) : Space (wires w m u) :=
  ket (basisBits m u s.val (zeros _))

def dest (m u : ℕ) (s : Labels w) (p : Orders s.val) :=
  basisBits m u s.val (code (fun i => p.val i))

def target (m u : ℕ) (s : Labels w) : Space (wires w m u) :=
  ((Real.sqrt (Fintype.card (Orders s.val)) : ℂ))⁻¹ •
    ∑ p, ket (dest m u s p)

theorem join_eq {x x' : Bits n} {y y' : Bits m} :
    join x y = join x' y' ↔ x = x' ∧ y = y' :=
  UniformDigitCoin.join_eq _ _ _ _

theorem basis_eq (s t : Vec w) (x y : Bits (width (Vec w))) :
    basisBits m u s x = basisBits m u t y ↔ s = t ∧ x = y := by
  simp only [basisBits,join_eq,and_true]
  constructor
  · intro h
    constructor
    · apply Encoding.inj
      funext j
      simpa only [Fin.append_left] using congrFun h (Fin.castAdd (width (Vec w)) j)
    · funext j
      simpa only [Fin.append_right] using congrFun h (Fin.natAdd (width (Vec w)) j)
  · rintro ⟨rfl,rfl⟩
    rfl

theorem dest_eq (s : Labels w) (p q : Orders s.val) :
    dest m u s p = dest m u s q ↔ p = q := by
  rw [dest,dest,basis_eq,and_iff_right rfl]
  exact ⟨fun h => Subtype.ext (Equiv.ext (congrFun (Encoding.inj h))),fun h => h ▸ rfl⟩

theorem dest_ne {s t : Labels w} (h : s ≠ t) (p : Orders s.val) (q : Orders t.val) :
    dest m u s p ≠ dest m u t q := by
  exact fun he => h (Subtype.ext ((basis_eq _ _ _ _).mp he).1)

theorem source_inner (s t : Labels w) :
    ⟪source m u s,source m u t⟫_ℂ = if s = t then 1 else 0 := by
  rw [source,source,UniformDigitCore.ket_read]
  simp [ket,basis_eq,Subtype.val_inj]

theorem target_inner (s t : Labels w) :
    ⟪target m u s,target m u t⟫_ℂ = if s = t then 1 else 0 := by
  rw [target,target,inner_smul_left,inner_smul_right,sum_inner]
  by_cases h : s = t
  · subst t
    let N := Fintype.card (Orders s.val)
    have hp : 0 < N := Fintype.card_pos_iff.mpr ⟨⟨1,fun _ => rfl⟩⟩
    have hsq : (Real.sqrt N : ℂ)^2 = (N:ℂ) :=
      by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)
    have hh (p : Orders s.val) :
        ⟪ket (dest m u s p), ∑ q, ket (dest m u s q)⟫_ℂ = 1 := by
      rw [inner_sum]
      simp only [UniformDigitCore.ket_read]
      simp [ket,dest_eq]
    simp [hh]
    change (Real.sqrt N : ℂ)⁻¹ * ((Real.sqrt N : ℂ)⁻¹ * N) = 1
    rw [← mul_assoc,← mul_inv,← sq,hsq,inv_mul_cancel₀]
    exact Nat.cast_ne_zero.mpr hp.ne'
  · rw [if_neg h,Finset.sum_eq_zero,mul_zero,mul_zero]
    intro p _
    rw [inner_sum]
    exact Finset.sum_eq_zero (fun q _ => by
      rw [UniformDigitCore.ket_read]
      simp [ket,dest_ne h p q])

def seedMask (w m u : ℕ) : Bits (wires w m u) :=
  join (join (Fin.append (zeros (width (Vec w))) (code (id : Vec w)))
    (zeros (width (Bundle w m)))) (zeros u)

theorem xor_join (x z : Bits n) (y t : Bits m) :
    (fun i => join x y i ^^ join z t i) = join (fun i => x i ^^ z i) (fun i => y i ^^ t i) := by
  apply bits_ext <;> intro i <;> simp [join_left,join_right]

theorem xor_append (x z : Bits n) (y t : Bits m) :
    (fun i => Fin.append x y i ^^ Fin.append z t i) =
      Fin.append (fun i => x i ^^ z i) (fun i => y i ^^ t i) := by
  funext i
  cases i using Fin.addCases <;> simp

theorem prepare_id (w m u : ℕ) :
    ∃ c : Circuit (wires w m u), c.length ≤ wires w m u ∧
      ∀ s : Labels w, run c (source m u s) = ket (basisBits m u s.val (code (id : Vec w))) := by
  obtain ⟨c,hc,e⟩ := xor_partial (seedMask w m u) Finset.univ
  refine ⟨c,by simpa using hc,?_⟩
  intro s
  rw [source,e]
  apply congrArg ket
  unfold xorSelected basisBits seedMask
  simp only [Finset.mem_univ,if_true,xor_join]
  have h : (fun i => Fin.append (code s.val) (zeros (width (Vec w))) i ^^
      Fin.append (zeros (width (Vec w))) (code (id : Vec w)) i) =
      Fin.append (code s.val) (code (id : Vec w)) := by
    exact (xor_append _ _ _ _).trans (by simp only [zeros,Bool.false_xor,Bool.xor_false])
  exact congrArg₂ join (congrArg₂ join h rfl) rfl

end FourierSchur.Fisher

end
end

-- Refine Shift
section

/-! # Wiring for appending and peeling one key bit

Within a word the new bit occupies the least significant wire.
The previous prefix is shifted by one wire position.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RefineShift
open RefineCode RefineKeys Model BitCircuit RoutingCircuit RoutingRecord
open FisherParallel (Raw)
open SortedJoin (code_word width_word pack key_pack update_pack key_cost)
variable {n d h : ℕ}

theorem pack_bit (x : Word h) (b : Bool) :
    (pack x b).val.testBit 0 = b := by
  simpa only [SortedJoin.updateBit,Bool.not_not] using congrArg (!·) (update_pack x b)

theorem pack_cost (h : ℕ) :
    HasCost (fun x : Word h × Bool => pack x.1 x.2) 0 := by
  apply PrefixCircuit.assemble
  apply From.wires
  intro i
  by_cases hi : i.val = 0
  · simp_rw [code_word,hi,pack_bit]
    exact (From.self _).snd
  let j : Fin (width (Word h)) := ⟨i.val-1,by
    rw [width_word]
    have := i.isLt.trans_eq (width_word (h+1))
    omega⟩
  have he (w : Word h) (b : Bool) : code (pack w b) i = code w j := by
    rw [code_word,code_word,show i.val = j.val+1 by unfold j; simp; omega,
      ← Nat.testBit_div_two]
    exact congrArg (fun u : Word h => u.val.testBit j.val) (key_pack w b)
  simp_rw [he]
  exact (From.self _).fst.bit j

theorem unpack_cost (h : ℕ) :
    HasCost (fun x : Word (h+1) => x.val.testBit 0) 0 := by
  refine HasCost.rewire (fun _ => ⟨0,by rw [width_word]; omega⟩) ?_
  intro x
  funext i
  exact code_word x ⟨0,by rw [width_word]; omega⟩

variable {X : Type}

theorem append_from (K : X → Keys n h) (z : X → Bits n) :
    From (fun x => (K x,z x)) (fun x => RefineKeys.append (K x) (z x)) 0 := by
  let u := From.self (fun x => (K x,z x))
  apply From.wires
  intro i
  exact ((u.fst.get i).pair (u.snd.get i)).map (pack_cost h)

theorem recover_from (K : X → Keys n h) (z : X → Bits n) :
    From (fun x => RefineKeys.append (K x) (z x)) (fun x => (K x,z x)) 0 := by
  let u := From.self (fun x => RefineKeys.append (K x) (z x))
  refine From.pair (s:=0) (t:=0) ?_ ?_
  · apply From.wires
    intro i
    have v : ∀ x, SortedJoin.key (RefineKeys.append (K x) (z x) i) = K x i :=
      fun x => key_pack (K x i) (z x i)
    simpa only [v] using (u.get i).map (key_cost h)
  · apply From.wires
    intro i
    have v : ∀ x, (RefineKeys.append (K x) (z x) i).val.testBit 0 = z x i :=
      fun x => pack_bit (K x i) (z x i)
    simpa only [v] using (u.get i).map (unpack_cost h)

theorem wrap (z : X → Bits n) : From z (fun x => Raw.mk (z x)) 0 :=
  (From.self _).map (Fisher.raw_flags n)

theorem unwrap (z : X → Bits n) : From (fun x => Raw.mk (z x)) z 0 := by
  apply From.wires
  intro i
  exact (From.self (fun x => Raw.mk (z x))).bit i

theorem width_keys (n h : ℕ) : width (Keys n h) = n*h := by
  rw [width_function,Fintype.card_fin,width_word]

theorem width_records (n d : ℕ) :
    width (RefineCode.Data n d) = n*(Nat.clog 2 n + Nat.clog 2 n + Nat.clog 2 d) := by
  rw [width_function,Fintype.card_fin,width_product,width_product]
  rfl

theorem width_tab (n : ℕ) : width (Tab n) = n*(Nat.clog 2 n + Nat.clog 2 n) := by
  rw [width_function,Fintype.card_fin,width_product]
  rfl

theorem width_raw (n : ℕ) : width (Raw n) = n := rfl

end FourierSchur.RefineShift

end
end

-- Label Conversion Address
section

/-!
# Lemma 4.5. Address fields in the compact encoding

Coordinate fields in the original code fit [0,n). During conversion we
use one common width allowing the endpoint n. Cropping first checks the
range to specify a total circuit even on unused bit strings.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.LabelConversion

open BitCircuit RoutingCircuit RoutingRecord

variable {n d : ℕ}

def expand (i : Fin n) : Index n := idx n i.val

def trim (hn : 0 < n) (i : Index n) : Fin n :=
  if h : i.val < n then ⟨i.val,h⟩ else ⟨0,hn⟩

theorem trim_expand (hn : 0 < n) (i : Fin n) : trim hn (expand i) = i := by
  have he : (expand i).val = i.val := idx_val i.isLt.le
  apply Fin.ext
  simp [trim,he,i.isLt]

theorem expand_cost (n : ℕ) : HasCost (@expand n) (digits n*2) := by
  have h : ∀ j, HasCost (fun i : Fin n => code (expand i) j) 2 := by
    intro j
    by_cases hj : j.val < Nat.clog 2 n
    · refine (HasCost.rewire (fun _ => (⟨j.val,hj⟩ : Fin (width (Fin n)))) ?_).mono (by decide)
      intro i
      funext k
      rw [Function.comp_apply,code_fin]
      change i.val.testBit j.val = code (expand i) j
      rw [SortedJoin.code_word]
      exact congrArg (fun x : ℕ => x.testBit j.val) (idx_val i.isLt.le).symm
    · have he : (fun i : Fin n => code (expand i) j) = fun _ => false := by
        funext i
        rw [SortedJoin.code_word]
        have hf := Nat.le_pow_clog (by decide : 1 < 2) n
        change (idx n i.val).val.testBit j.val = false
        rw [idx_val i.isLt.le]
        exact Nat.testBit_lt_two_pow (i.isLt.trans_le
          (hf.trans (Nat.pow_le_pow_right (by decide) (le_of_not_gt hj))))
      rw [he]
      exact HasCost.const _ _
  have he := ofCode (f := @expand n) h
  rw [SortedJoin.width_word] at he
  exact he

theorem trim_cost (hn : 0 < n) : HasCost (trim hn) (digits n * (4*digits n+8)) := by
  have hcmp := Fisher.word_lt (digits n)
  unfold Compare at hcmp
  have h := hcmp.comp ((HasCost.const (Index n) (idx n n)).pair (HasCost.id _))
  have hh : ∀ j, HasCost (fun x : Index n => code (trim hn x) j) (4*digits n+8) := by
    intro j
    have hj : j.val < digits n :=
      lt_of_lt_of_le j.isLt (Nat.clog_mono_right _ (Nat.le_succ _))
    let k : Fin (width (Index n)) := ⟨j.val, hj.trans_eq (SortedJoin.width_word _).symm⟩
    have hk : HasCost (fun x : Index n => code x k) 0 :=
      HasCost.rewire (fun _ => k) (fun _ => rfl)
    have he : (fun x : Index n => code (trim hn x) j) =
        (fun x => decide (x < idx n n) && code x k) := by
      funext x
      rw [code_fin,SortedJoin.code_word]
      change (trim hn x).val.testBit j.val = (decide (x < idx n n) && x.val.testBit j.val)
      simp only [Fin.lt_def,idx_val le_rfl,trim]
      by_cases he : x.val < n <;> simp [he]
    rw [he]
    exact (BitArithmetic.gate (· && ·) h hk).mono (by omega)
  exact (ofCode hh).mono (Nat.mul_le_mul_right _ (Nat.clog_mono_right _ (Nat.le_succ _)))

def coordinates (t : Tableau n d) : (Fin n → Index n) × (Fin n → Index n) :=
  (fun i => expand (raw t i).1.1, fun i => expand (raw t i).1.2)

def symbols (t : Tableau n d) : Fin n → Fin d := fun i => (raw t i).2

def splitInput (t : Tableau n d) := (coordinates t, symbols t)

def splitNodes (n : ℕ) := n*(digits n*2) + n*(digits n*2)
def fuseNodes (n : ℕ) := n*(digits n*(4*digits n+8) + digits n*(4*digits n+8))

theorem split_cost (n d : ℕ) :
    From (@cellInput n d) (@splitInput n d) (splitNodes n) := by
  have h : From (@cellInput n d) (@raw n d) 0 :=
    (From.self _).map (unpack_cost_zero n (Record n d))
  have h₁ : From (@cellInput n d) (fun t i => (coordinates t).1 i) (n*(digits n*2)) := by
    apply From.tab
    intro i
    exact ((h.get i).fst.fst.map (expand_cost n)).weaken (by omega)
  have h₂ : From (@cellInput n d) (fun t i => (coordinates t).2 i) (n*(digits n*2)) := by
    apply From.tab
    intro i
    exact ((h.get i).fst.snd.map (expand_cost n)).weaken (by omega)
  have h₃ : From (@cellInput n d) (@symbols n d) 0 := From.wires fun i => (h.get i).snd
  exact (h₁.pair h₂).pair h₃

theorem fuse_cost (n d : ℕ) (hn : 0 < n) :
    From (@splitInput n d) (@cellInput n d) (fuseNodes n) := by
  have h : From (@splitInput n d) (@raw n d) (fuseNodes n) := by
    apply From.tab
    intro i
    have ht := From.self (@splitInput n d)
    have h₁ := (ht.fst.fst.get i).map (trim_cost hn)
    have h₂ := (ht.fst.snd.get i).map (trim_cost hn)
    have h₃ := (ht.snd.get i)
    have hs := (h₁.pair h₂).pair h₃
    simp only [splitInput,coordinates,trim_expand,symbols] at hs
    exact hs.weaken (by omega)
  exact h.map (pack_cost_zero n _)

end FourierSchur.LabelConversion

end
end

-- Label Conversion Layout
section

/-!
# Lemma 4.5. Row and level offsets

Flattening an R by R array in row-major order makes the pair (row,rank)
a monotone key on the cells. Its lower and upper endpoints include
all earlier rows. These identities also cover empty rows and levels.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.LabelConversion

open Finset

variable {n R : ℕ}

/-- Flat address of row r and level k. -/
def slot (r k : Fin R) : Fin (R*R) := finProdFinEquiv (r,k)

def coord (j : Fin (R*R)) : Fin R × Fin R := finProdFinEquiv.symm j

@[simp]
theorem slot_coord (j : Fin (R*R)) : slot (coord j).1 (coord j).2 = j := by
  exact finProdFinEquiv.apply_symm_apply j

@[simp]
theorem coord_slot (r k : Fin R) : coord (slot r k) = (r,k) := by
  exact finProdFinEquiv.symm_apply_apply (r,k)

theorem slot_le {r s k l : Fin R} : slot r k ≤ slot s l ↔ r < s ∨ r = s ∧ k ≤ l := by
  change k.val + R*r.val ≤ l.val + R*s.val ↔ _
  rw [Nat.add_comm, Nat.add_comm l.val, Fin.lt_def, Fin.ext_iff, Fin.le_def]
  exact place_le k.isLt l.isLt

theorem slot_lt {r s k l : Fin R} : slot r k < slot s l ↔ r < s ∨ r = s ∧ k < l := by
  rw [← not_le, slot_le]
  omega

/-- The only semantic constraints needed on a ranked cell list. -/
structure Layout (n R : ℕ) where
  row : Fin n → Fin R
  level : Fin n → Fin R
  sorted : Monotone (fun i => slot (row i) (level i))

namespace Layout

def address (t : Layout n R) (i : Fin n) := slot (t.row i) (t.level i)

theorem monotone (t : Layout n R) : Monotone t.address := t.sorted

theorem row_mono (t : Layout n R) : Monotone t.row := by
  intro i j hij
  exact (slot_le.mp (t.sorted hij)).elim le_of_lt fun h => h.1.le

/-- The number of cells in all rows before r, including r=R. -/
def offset (t : Layout n R) (r : ℕ) : ℕ := #{i | (t.row i).val < r}

/-- Column at a zero-based index in the flat list. -/
def column (t : Layout n R) (i : Fin n) : ℕ := i.val - t.offset (t.row i).val

/-- Length at an occupied alphabet level, inclusive. -/
def length (t : Layout n R) (r k : Fin R) : ℕ :=
  #{i | t.row i = r ∧ t.level i ≤ k}

/-- Global position of the first cell with key at least j. -/
def start (t : Layout n R) (j : Fin (R*R)) : ℕ :=
  #{i | t.address i < j}

theorem offset_le (t : Layout n R) (r : ℕ) : t.offset r ≤ n := by
  simpa [offset] using card_le_univ (univ.filter fun i => (t.row i).val < r)

theorem length_le (t : Layout n R) (r k : Fin R) : t.length r k ≤ n := by
  simpa [length] using card_le_univ (univ.filter fun i => t.row i = r ∧ t.level i ≤ k)

theorem start_le (t : Layout n R) (j : Fin (R*R)) : t.start j ≤ n := by
  simpa [start] using card_le_univ (univ.filter fun i => t.address i < j)

theorem column_le (t : Layout n R) (i : Fin n) : t.column i ≤ i.val := Nat.sub_le _ _

theorem offset_zero (t : Layout n R) : t.offset 0 = 0 := by
  simp [offset]

theorem split (t : Layout n R) (r : Fin R) (p : Fin n → Prop) [DecidablePred p] :
    t.offset r.val + #{i | t.row i = r ∧ p i} =
      #{i | t.row i < r ∨ t.row i = r ∧ p i} := by
  have hd : Disjoint (univ.filter fun i => (t.row i).val < r.val)
      (univ.filter fun i => t.row i = r ∧ p i) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact ((show t.row i < r from (mem_filter.mp hi).2).ne (mem_filter.mp hj).2.1)
  rw [offset, ← card_union_of_disjoint hd]
  congr 1
  ext i
  simp only [mem_union,mem_filter,mem_univ,true_and,Fin.lt_def]

theorem offset_succ (t : Layout n R) (r : Fin R) :
    t.offset (r.val+1) = t.offset r.val + t.length r ⟨R-1,by have := r.isLt; omega⟩ := by
  rw [length, t.split r (fun i => t.level i ≤ ⟨R-1,by have := r.isLt; omega⟩), offset]
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,Fin.lt_def,Fin.le_def,Fin.ext_iff]
  have := (t.level i).isLt
  omega

theorem offset_length (t : Layout n R) (r k : Fin R) :
    t.offset r.val + t.length r k = #{i | t.address i ≤ slot r k} := by
  rw [length, t.split r (fun i => t.level i ≤ k)]
  congr 1
  ext i
  simp [address,slot_le]

theorem start_formula (t : Layout n R) (r k : Fin R) :
    t.start (slot r k) = t.offset r.val +
      if h : 0 < k.val then t.length r ⟨k.val-1,by omega⟩ else 0 := by
  split
  · rename_i h
    rw [t.offset_length, start]
    congr 1
    ext i
    simp only [mem_filter,mem_univ,true_and,address,slot_lt,slot_le]
    simp only [Fin.lt_def,Fin.le_def]
    omega
  · rw [add_zero,start,offset]
    congr 1
    ext i
    simp only [mem_filter,mem_univ,true_and,address,slot_lt]
    omega

theorem start_mono (t : Layout n R) : Monotone t.start := by
  intro i j hij
  apply card_le_card
  intro k hk
  exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hk).2 hij⟩

theorem start_le_iff (t : Layout n R) (j : Fin (R*R)) (i : Fin n) :
    t.start j ≤ i.val ↔ j ≤ t.address i := by
  constructor
  · intro h
    by_contra! hi
    have hsub : Iic i ⊆ univ.filter (fun k => t.address k < j) := fun k hk =>
      mem_filter.mpr ⟨mem_univ _, (t.monotone (mem_Iic.mp hk)).trans_lt hi⟩
    have hc : #(Iic i) ≤ t.start j := card_le_card hsub
    rw [Fin.card_Iic] at hc
    omega
  · intro h
    rw [← Fin.card_Iio i]
    apply card_le_card
    intro k hk
    exact mem_Iio.mpr (lt_of_not_ge fun he =>
      (mem_filter.mp hk).2.not_ge (h.trans (t.monotone he)))

theorem offset_at (t : Layout n R) (i : Fin n) : t.offset (t.row i).val ≤ i.val := by
  rw [← Fin.card_Iio i]
  apply card_le_card
  intro j hj
  exact mem_Iio.mpr (lt_of_not_ge fun h =>
    (show t.row j < t.row i from (mem_filter.mp hj).2).not_ge (t.row_mono h))

theorem upper_last (t : Layout n R) (r k : Fin R) (i : Fin n)
    (hr : t.row i = r) (hi : t.address i ≤ slot r k)
    (hm : ∀ j, t.address j ≤ slot r k → j ≤ i) :
    t.length r k = t.column i + 1 := by
  have hset : (univ.filter fun j => t.address j ≤ slot r k) = Iic i := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_Iic]
    exact ⟨hm j, fun hj => (t.monotone hj).trans hi⟩
  have hh := t.offset_length r k
  rw [hset, Fin.card_Iic] at hh
  rw [column, hr]
  have he := t.offset_at i
  rw [hr] at he
  omega

end Layout
end FourierSchur.LabelConversion

end
end

-- Sign Post
section

/-! # Lemma 5.4. A clean signed-transpose circuit on all Fourier output labels

The transpose acts first. The two subsequent row-reading phases are therefore
evaluated at the target label, as required in the coherent reduction.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SignPost
open scoped Classical
open Model GateBounds FourierCode NandCompiler Transpose
open SignPostSwap SignPostKeys

variable {n u : ℕ}

def oneCost (n : ℕ) := keyCost n + SignSort.cost n (keySize n)
def cost (n : ℕ) := 4*(code n).wires + 2*(384*oneCost n+3)

theorem cost_le (n : ℕ) :
    cost n ≤ 100000000 * (n+1) * (Nat.clog 2 (n+1)+1)^3 := by
  let a := Nat.clog 2 (n+1)
  let L := a+1
  have h : Nat.clog 2 n ≤ a := Nat.clog_mono_right 2 (Nat.le_succ n)
  have ht : a+1 ≤ L^3 := Nat.le_self_pow (by decide) _
  have h₁ := Nat.mul_le_mul_left (1000*n) (Nat.pow_le_pow_left
    (show a+a+Nat.clog 2 n+1 ≤ 3*L by unfold L; omega) 3)
  have h₂ := Nat.mul_le_mul_left n ht
  have h₃ := Nat.mul_le_mul_left n (show 1 ≤ L^3 by omega)
  change 4*((n*4+1)*a) + 2*(384*(n*(10*a+9)+(1000*n*(a+a+Nat.clog 2 n+1)^3+2))+3)
    ≤ 100000000 * (n+1) * L^3
  nlinarith only [ht,h₁,h₂,h₃,Nat.zero_le n,Nat.zero_le a]

theorem parity (b : Bool) (p : Pairs n) :
    (if SignSort.parity (keys b p) then (-1:ℂ) else 1) = (sigma (chosen p b) : ℂ) := by
  have h : p.1.val ≤ n := Nat.le_of_lt_succ p.1.isLt
  have e := SignSort.parity_eq (keys b p) (SignSort.extend h (order p b))
    (strict b p _ (SignSort.extend_live _ _) (SignSort.extend_other _ _))
  rw [SignSort.extend_sign] at e
  change _ = ((sign (order p b) : ℝ) : ℂ)
  rw [← e]
  split <;> simp

theorem phase (b : Bool) (hu : 16*oneCost n + 1 ≤ u) :
    ∃ c : Circuit ((code n).wires + u), c.length ≤ 384*oneCost n+3 ∧ ∀ p,
      run c (clean _ u (ket ((code n).output p))) =
        (sigma (chosen p b) : ℂ) • clean _ u (ket ((code n).output p)) := by
  obtain ⟨c,hc,ec⟩ := SignPostPhase.phase_with_room (code n).output _
    ((keys_cost n b).map (SignSort.parity_cost _ _)) hu
  exact ⟨c,hc,fun p => (ec p).trans (by rw [parity])⟩

def coeff (p : Pairs n) : ℂ := ((sigma p.2.2.1 * sigma p.2.2.2 : ℝ) : ℂ)

theorem basis (n u : ℕ) (hu : cost n ≤ u) :
    ∃ c : Circuit ((code n).wires + u), c.length ≤ cost n ∧ ∀ p,
      run c (clean _ u (ket ((code n).output p))) =
        coeff (flip p) • clean _ u (ket ((code n).output (flip p))) := by
  unfold cost at hu
  obtain ⟨s,hs,es⟩ := swap (show (code n).wires ≤ u by omega)
  have hw : 16*oneCost n + 1 ≤ u := by omega
  obtain ⟨a,ha,ea⟩ := phase true hw
  obtain ⟨d,hd,ed⟩ := phase false hw
  refine ⟨s ++ a ++ d,?_,?_⟩
  · rw [List.length_append,List.length_append]
    unfold cost
    omega
  intro p
  rw [run_append,run_append,es,ea,map_smul,ed,smul_smul,coeff,
    Complex.ofReal_mul,mul_comm]
  rfl

theorem load_eq {I : Type} [Fintype I] {m : ℕ} (e : I ↪ Bits m) (x : I → ℂ) :
    load e x = ∑ i, x i • ket (e i) := by
  apply Finset.sum_congr rfl
  intro i _
  apply PiLp.ext
  intro z
  by_cases h : z = e i <;> simp [ket,h]

theorem post_at (y : Pairs n → ℂ) (p : Pairs n) :
    SignReduction.post y (flip p) = coeff (flip p) * y p := by
  change coeff (flip p) * y (flip (flip p)) = _
  rw [flip_twice n p]

theorem post_with_room (n u : ℕ) (hu : cost n ≤ u) :
    ∃ c : Circuit ((code n).wires + u), c.length ≤ cost n ∧ ∀ y,
      run c (clean _ u (load (code n).output y)) =
        clean _ u (load (code n).output (SignReduction.post y)) := by
  obtain ⟨c,hc,ec⟩ := basis n u hu
  refine ⟨c,hc,fun y => ?_⟩
  rw [load_eq,load_eq,map_sum,map_sum,map_sum,
    ← Equiv.sum_comp (flipPerm n) (fun i =>
      clean _ u (SignReduction.post y i • ket ((code n).output i)))]
  apply Finset.sum_congr rfl
  intro p _
  rw [show flipPerm n p = flip p by rfl,post_at,map_smul,map_smul,
    ec,smul_smul,mul_comm,map_smul]

theorem post (n : ℕ) :
    ∃ u : ℕ, u ≤ cost n ∧ ∃ c : Circuit ((code n).wires + u), c.length ≤ cost n ∧ ∀ y,
      run c (clean _ u (load (code n).output y)) =
        clean _ u (load (code n).output (SignReduction.post y)) :=
  ⟨_,le_rfl,post_with_room n _ le_rfl⟩

/-- Row order and column order differ by a shape-dependent permutation.
Its two signs cancel, so the same product can be evaluated before the flip. -/
theorem coeff_flip (p : Pairs n) : coeff (flip p) = coeff p := by
  rcases p with ⟨k,s,P,Q⟩
  let π := ((rowOrder (shape s)).trans (cells s).symm).trans (rowOrder s).symm
  have e (T : Tableaux.SYT s) : sigma (tableau s T) = sigma T * sign π := by
    rw [sigma,sigma,← sign_mul]
    apply congrArg sign
    apply Equiv.ext
    intro i
    change T.val ((cells s).symm (rowOrder (shape s) i)) =
      T.val (rowOrder s ((rowOrder s).symm _))
    rw [Equiv.apply_symm_apply]
    rfl
  change ((sigma (tableau s P) * sigma (tableau s Q) : ℝ) : ℂ) =
    ((sigma P * sigma Q : ℝ) : ℂ)
  rw [e,e,mul_mul_mul_comm,← sq,sign_sq,mul_one]

theorem post_twice (y : Pairs n → ℂ) : SignReduction.post (SignReduction.post y) = y := by
  funext p
  change coeff p * SignReduction.post y (flip p) = _
  rw [post_at,coeff_flip,← mul_assoc,← sq,coeff,← Complex.ofReal_pow,mul_pow,
    sigma_sq,sigma_sq,one_mul,Complex.ofReal_one,one_mul]

end FourierSchur.SignPost

end
end

-- Sign Sort Phase
section

/-! # Exact input permutation sign for a Fourier register
Write the identity at every inactive record when forming the sorting keys.
Parity therefore agrees with the permutation at the live length, including
empty and singleton lengths. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SignSort
open GateBounds Model Transpose RoutingCircuit
open NandCompiler (ket)
open BitCircuit (HasCost)
open scoped Classical
variable {n : ℕ}

def padded (x : Images n) := extend (Nat.lt_succ_iff.mp x.1.isLt) x.2

def slot (x : Images n) (i : Fin n) : BitVec (d (n+1)) :=
  toBits (padded x i).castSucc

theorem slot_val (x : Images n) (i : Fin n) : (slot x i).toNat = (padded x i).val :=
  toBits_val _

theorem phase_value (x : Images n) :
    (if parity (slot x) then (-1 : ℂ) else 1) = (sign x.2 : ℂ) := by
  have h : StrictMono (fun i => (slot x ((padded x).symm i)).toNat) := by
    intro i j hij
    simp only [slot_val,Equiv.apply_symm_apply]
    exact hij
  have hs := parity_eq (slot x) (padded x).symm h
  have hi : sign (padded x).symm = sign (padded x) := by
    change sign (padded x)⁻¹ = _
    simp [sign]
  rw [hi,padded,extend_sign] at hs
  rw [← hs]
  split <;> simp

def chooseSlot (i : Fin n) (a : BitVec (d (n+1)) × BitVec (d (n+1))) :=
  if (toBits i.castSucc).ult a.1 then a.2 else toBits i.castSucc

theorem choose_cost (i : Fin n) :
    HasCost (chooseSlot i) (7*d (n+1)+9) := by
  let B := BitVec (d (n+1))
  have c := HasCost.const (B × B) (toBits i.castSucc)
  have h := (unsigned _).comp ((HasCost.fst B B).pair c)
  have e := (RoutingCircuit.select B).comp (h.pair ((HasCost.snd B B).pair c))
  exact e.mono (by change 0+2+(4*d (n+1)+5)+(0+2)+d (n+1)*3 ≤ _; omega)

def pos (i : Fin n) : Fin (n*4+1) := (finProdFinEquiv (i,(0:Fin 4))).succ

theorem choose_slot (i : Fin n) (x : Images n) :
    chooseSlot i (toBits (FourierCode.fields (FourierCode.images x) 0),
      toBits (FourierCode.fields (FourierCode.images x) (pos i))) = slot x i := by
  rcases x with ⟨l,g⟩
  rw [chooseSlot,BitVec.ult_eq_decide,toBits_val,toBits_val,FourierCode.first]
  change (if decide (i.val < l.val) then _ else _) = _
  by_cases h : i.val < l.val
  · rw [if_pos (decide_eq_true h),slot,padded]
    apply congrArg toBits
    apply Fin.ext
    rw [Fin.val_castSucc,extend_live _ _ i h]
    exact FourierCode.image_record l g i h
  · rw [if_neg (by simp [h]),slot,padded,extend_other _ _ i h]

theorem slots (n : ℕ) :
    From (fun x : Images n => (FourierCode.code n).input x) slot (n*(7*d (n+1)+9)) := by
  apply From.tab
  intro i
  have a := SignPostRead.read (FourierCode.images (n:=n)) 0
  have b := SignPostRead.read (FourierCode.images (n:=n)) (pos i)
  have h := ((a.pair b).map (choose_cost i)).weaken
    (show 0+0+(7*d (n+1)+9) ≤ 7*d (n+1)+9 by omega)
  simp only [choose_slot] at h
  exact h

def preCost (n : ℕ) := 100000000 * (n+1) * (Nat.clog 2 (n+1)+1)^3

def fee (n : ℕ) := n*(7*d (n+1)+9) + cost n (d (n+1))

theorem fee_le (n : ℕ) :
    384*fee n+3 ≤ preCost n := by
  let L := d (n+1)+1
  have hl : 1 ≤ L := by unfold L; omega
  have ha : d n ≤ d (n+1) :=
    Nat.clog_le_of_le_pow ((Nat.le_succ n).trans (Nat.le_pow_clog (by decide : 1 < 2) _))
  have h₁ := Nat.mul_le_mul_left (1000*n) (Nat.pow_le_pow_left
    (show d (n+1)+d n+1 ≤ 2*L by unfold L; omega) 3)
  have h₂ : n*(7*d (n+1)+9) ≤ n*(9*L^3) := by
    apply Nat.mul_le_mul_left
    have hs : L ≤ L^3 := Nat.le_self_pow (by decide) _
    unfold L at *
    omega
  have h₃ := Nat.pow_le_pow_left hl 3
  have h₄ := Nat.mul_le_mul_left n h₃
  change 384*(n*(7*d (n+1)+9)+(1000*n*(d (n+1)+d n+1)^3+2))+3 ≤
    100000000 * (n+1) * L^3
  nlinarith only [h₁,h₂,h₃,h₄,Nat.zero_le n]

theorem pre_with_room (n u : ℕ) (hu : preCost n ≤ u) :
    ∃ c : Circuit ((FourierCode.code n).wires + u), c.length ≤ preCost n ∧
      ∀ x, run c (clean _ u (load (FourierCode.code n).input x)) =
        clean _ u (load (FourierCode.code n).input (SignReduction.pre x)) := by
  have hc : From (fun x : Images n => (FourierCode.code n).input x)
      (fun x => parity (slot x)) (fee n) :=
    (slots n).map (parity_cost n (d (n+1)))
  have h := fee_le n
  obtain ⟨c,hc',ec⟩ := SignPostPhase.phase_with_room _ _ hc (u:=u) (by omega)
  refine ⟨c,hc'.trans h,fun x => ?_⟩
  have single (i : Bits (FourierCode.code n).wires) (v : ℂ) :
      (PiLp.single 2 i v : Space (FourierCode.code n).wires) = v • ket i := by
    apply PiLp.ext
    intro j
    by_cases h : j = i <;> simp [ket,PiLp.smul_apply,h]
  simp only [load,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [single,single,map_smul,map_smul,map_smul,ec,phase_value,
    smul_smul,SignReduction.pre,mul_comm]

theorem pre (n : ℕ) :
    ∃ u : ℕ, u ≤ preCost n ∧ ∃ c : Circuit ((FourierCode.code n).wires + u),
      c.length ≤ preCost n ∧ ∀ x, run c (clean _ u (load (FourierCode.code n).input x)) =
        clean _ u (load (FourierCode.code n).input (SignReduction.pre x)) :=
  ⟨preCost n,le_rfl,pre_with_room n _ le_rfl⟩

end FourierSchur.SignSort

end
end

-- Label Rank Lookup
section

/-! # Two uses of a sorted join in Lemma 4.5

Forward routing sends all equal ranks with their common payload into just
one dictionary slot. Reverse routing answers every cell's query from the
compact dictionary. Both directions sort only n + min(n,d) records. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.LabelRank
open BitCircuit RoutingCircuit RoutingRecord LabelRankBits
open LabelRankJoin (Source)
open LabelRankCost (mass mass_ge budget_eq join_bound cast_bound)
variable {n d : ℕ}

def slot (j : Fin (min n d)) : Word (Nat.clog 2 (n+1)) :=
  ⟨j.val,(j.isLt.trans_le (min_le_left _ _)).trans_le
    ((Nat.le_succ n).trans (Nat.le_pow_clog (by decide) (n+1)))⟩

def gather (x : Fin n → Fin d) : Source (Nat.clog 2 (n+1)) (Nat.clog 2 d) n (min n d) :=
  (fun i => (rank x i,letter (x i)),slot)

def scatter (x : Fin n → Fin d) : Source (Nat.clog 2 (n+1)) (Nat.clog 2 d) (min n d) n :=
  (fun j => (slot j,(alphabet x j).2), rank x)

theorem alphabet_at (x : Fin n → Fin d) (i : Fin n) (j : Fin (min n d))
    (he : rank x i = slot j) : alphabet x j = (true,letter (x i)) := by
  have ej := congrArg Fin.val he.symm
  have hj : j = ⟨(rank x i).val,rank_lt x i⟩ := Fin.ext ej
  rw [hj]
  exact Prod.ext (alphabet_spec x i).1 (Fin.ext (alphabet_spec x i).2)

theorem gather_eq (x : Fin n → Fin d) :
    LabelRankJoin.lookup (gather x) = alphabet x := by
  funext j
  rcases LabelRankJoin.spec (gather x) j with ⟨he,hn⟩|⟨i,hi,he⟩
  · rw [he]
    apply Eq.symm
    apply alphabet_unused
    by_contra! h
    obtain ⟨i,hi⟩ := rank_surj x j.val h
    exact hn i (Fin.ext hi)
  · rw [he,alphabet_at x i j hi]
    rfl

theorem scatter_eq (x : Fin n → Fin d) (i : Fin n) :
    (LabelRankJoin.lookup (scatter x) i).2 = letter (x i) := by
  rcases LabelRankJoin.spec (scatter x) i with ⟨_,hn⟩|⟨j,hj,he⟩
  · exact (hn ⟨(rank x i).val,rank_lt x i⟩ rfl).elim
  · rw [he]
    exact congrArg Prod.snd (alphabet_at x i j hj.symm)

abbrev initial (x : Fin n → Fin d) := (x,rank x)
abbrev compact (x : Fin n → Fin d) := (alphabet x,rank x)

theorem gather_cost (n d : ℕ) :
    From (initial (n:=n) (d:=d)) gather 2 := by
  have h := From.self (initial (n:=n) (d:=d))
  have hv : From (initial (n:=n) (d:=d)) (fun x => (gather x).1) 0 := by
    apply From.wires
    intro i
    exact (h.snd.get i).pair ((h.fst.get i).map (widen_cost d))
  exact hv.pair (const _ (slot (n:=n) (d:=d)))

theorem scatter_cost (n d : ℕ) :
    From (compact (n:=n) (d:=d)) scatter (min n d*2) := by
  have h := From.self (compact (n:=n) (d:=d))
  have hdic : From (compact (n:=n) (d:=d)) (fun x => (scatter x).1) (min n d*2) := by
    apply From.tab
    intro j
    exact (const _ (slot j)).pair (h.fst.get j).snd
  exact hdic.pair h.snd

theorem alphabet_cost (n d : ℕ) (hn : 2 ≤ n) :
    From (initial (n:=n) (d:=d)) compact (12000000 * mass n d) := by
  have h := (gather_cost n d).trans ((LabelRankJoin.lookup_cost (Nat.clog 2 (n+1)) (Nat.clog 2 d)
    n (min n d)).restrict gather)
  simp_rw [gather_eq] at h
  refine (h.pair (From.self _).snd).weaken ?_
  have hm := mass_ge d hn
  have hj := join_bound hn d (le_refl n) (min_le_left n d) (by omega)
  unfold LabelRankJoin.cost
  omega

theorem scatter_output (n d : ℕ) (hd : 2 ≤ d) :
    From (fun x : Fin n → Fin d => LabelRankJoin.lookup (scatter x))
      (fun x => x) (n*(7*Nat.clog 2 d+9)) := by
  have hp : 0 < d := by omega
  apply From.tab
  intro i
  let f := fun x : Fin n → Fin d => LabelRankJoin.lookup (scatter x)
  have h := ((From.self f).get i).snd.map (narrow_cost hp)
  have he (x : Fin n → Fin d) : narrow hp (f x i).2 = x i := by
    unfold f
    rw [scatter_eq]
    exact narrow_widen hp _
  simp_rw [he] at h
  exact h.weaken (by omega)

theorem backward (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    From (fun x : Fin n → Fin d => (alphabet x,rank x)) (fun x => x) (budget n d) := by
  have h := (scatter_cost n d).trans ((LabelRankJoin.lookup_cost (Nat.clog 2 (n+1)) (Nat.clog 2 d)
    (min n d) n).restrict scatter)
  refine (h.trans (scatter_output n d hd)).weaken ?_
  have hm := mass_ge d hn
  have hj := join_bound hn d (min_le_left n d) (le_refl n) (by omega)
  have hc := cast_bound hn d
  rw [budget_eq]
  unfold LabelRankJoin.cost
  omega

end FourierSchur.LabelRank

end
end

-- Pulse Sparse Table
section

/-!
# Appendix H.1. Inserting vacuum words and deleting them again

The first stable sort puts every stored label before the newly requested zeros
with the same address. An adjacent comparison retains just the first record
of each run. A second sort moves all holes to the end.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.StableRouting
namespace FourierSchur.PulseSparse

variable {p b m K : ℕ}

def sort (t : Table p b m) (i : Fin m) : Row p b :=
  let r := ofLex (unpack ((result t).1 ⟨i.val,i.isLt.trans_le (Primitives.width_clog m)⟩))
  let c := ofLex r.2
  (c.1,(ofLex c.2).2)

theorem sort_spec (t : Table p b m) :
    ∃ σ : Equiv.Perm (Fin m), (∀ i, sort t i = t (σ i)) ∧
      Monotone (fun i => (sort t i).1) ∧
      (∀ i j, i ≤ j → (sort t i).1 = (sort t j).1 → σ i ≤ σ j) := by
  obtain ⟨σ,hs,hm,ho⟩ := SortedJoin.stable_all t
  have e (i : Fin m) : sort t i = t (σ i) := by
    rw [sort,hs i,tag,dif_pos (σ i).isLt]
    rfl
  refine ⟨σ,e,?_,?_⟩
  · intro i j hij
    simpa only [e] using (show (sort t i).1 ≤ (sort t j).1 by
      rw [e,e]; exact hm i j hij)
  · intro i j hij h
    rw [e,e] at h
    exact ho i j hij h

theorem finish (x : Modes p b) (S : Finset (Word p)) (t : Table p b m) (hs : S.card ≤ m)
    (sound : ∀ i, t i = blank p b ∨ ∃ a ∈ S, t i = (key a, x a))
    (hit : ∀ a ∈ S, ∃ i, t i = (key a, x a))
    (unique : ∀ i j a, (t i).1 = key a → (t j).1 = key a → i = j) :
    sort t = rows m x S := by
  obtain ⟨σ,e,hm,_⟩ := sort_spec t
  refine Rep.ext ⟨hm,?_,?_,?_⟩ (rows_rep m x S hs)
  · intro i
    rw [e]
    exact sound (σ i)
  · intro a ha
    obtain ⟨i,hi⟩ := hit a ha
    exact ⟨σ.symm i,by rw [e,Equiv.apply_symm_apply,hi]⟩
  · intro i j a hi hj
    rw [e] at hi hj
    exact σ.injective (unique _ _ _ hi hj)

def fresh (t : Table p b m) (i : Fin m) : Bool :=
  if h : i.val = 0 then true else decide ((t ⟨i.val-1,by omega⟩).1 < (t i).1)

theorem fresh_iff {t : Table p b m} (ho : Monotone (fun i => (t i).1)) (i : Fin m) :
    fresh t i = true ↔ ∀ j, j < i → (t j).1 < (t i).1 := by
  rw [fresh]
  split
  · exact iff_of_true rfl (fun j hj => by omega)
  · rw [decide_eq_true_eq]
    constructor
    · intro h j hj
      exact lt_of_le_of_lt (ho (show j ≤ ⟨i.val-1,by omega⟩ by rw [Fin.le_def]; dsimp; omega)) h
    · exact fun h => h _ (by rw [Fin.lt_def]; dsimp; omega)

def clean (t : Table p b m) (i : Fin m) : Row p b :=
  if fresh t i then t i else blank p b

theorem clean_key (t : Table p b m) (i : Fin m) (a : Word p)
    (hi : (clean t i).1 = key a) : fresh t i = true ∧ (t i).1 = key a := by
  rw [clean] at hi
  split at hi
  · exact ⟨by assumption,hi⟩
  · exact ((key_lt a).ne hi.symm).elim

theorem clean_unique {t : Table p b m} (ho : Monotone (fun i => (t i).1))
    (i j : Fin m) (a : Word p) (hi : (clean t i).1 = key a) (hj : (clean t j).1 = key a) :
    i = j := by
  obtain ⟨hfi,ei⟩ := clean_key t i a hi
  obtain ⟨hfj,ej⟩ := clean_key t j a hj
  rcases lt_trichotomy i j with h|h|h
  · exact (((fresh_iff ho j).mp hfj i h).ne (ei.trans ej.symm)).elim
  · exact h
  · exact (((fresh_iff ho i).mp hfi j h).ne (ej.trans ei.symm)).elim

theorem first_exists {t : Table p b m} (ho : Monotone (fun i => (t i).1)) (a : Word p)
    (h : ∃ i, (t i).1 = key a) : ∃ i, fresh t i = true ∧ (t i).1 = key a := by
  let S := Finset.univ.filter fun i => (t i).1 = key a
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  let i := S.min' hs
  have hi : (t i).1 = key a := (Finset.mem_filter.mp (S.min'_mem hs)).2
  refine ⟨i,(fresh_iff ho i).mpr ?_,hi⟩
  intro j hj
  refine lt_of_le_of_ne (ho hj.le) ?_
  intro e
  exact hj.not_ge (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,e.trans hi⟩))

def addr (a : Option (Word p)) : Word (p+1) := a.elim (stop p) key

def seeds (q : Requests p K) (b : ℕ) (j : Fin K) : Row p b := (addr (q j),0)

def join (t : Table p b m) (q : Requests p K) : Table p b (m+K) :=
  Fin.append t (seeds q b)

def expand (t : Table p b m) (q : Requests p K) : Table p b (m+K) :=
  sort (clean (sort (join t q)))

variable {x : Modes p b} {S : Finset (Word p)} {t : Table p b m}

theorem join_sound (ht : Rep x (support x) t) (q : Requests p K) (i : Fin (m+K)) :
    join t q i = blank p b ∨ ∃ a ∈ domain x q, (join t q i).1 = key a := by
  cases i using Fin.addCases with
  | left j =>
    rw [join,Fin.append_left]
    rcases ht.sound j with e|⟨a,ha,e⟩
    · exact Or.inl e
    · exact Or.inr ⟨a,Finset.mem_union_left _ ha,congrArg Prod.fst e⟩
  | right j =>
    rw [join,Fin.append_right,seeds]
    cases h : q j with
    | none => exact Or.inl rfl
    | some a => exact Or.inr ⟨a,Finset.mem_union_right _ ((mem_occupied q a).mpr ⟨j,h⟩),rfl⟩

theorem join_hit (ht : Rep x (support x) t) (q : Requests p K) (a : Word p)
    (ha : a ∈ domain x q) : ∃ i, (join t q i).1 = key a := by
  rcases Finset.mem_union.mp ha with hx|hq
  · obtain ⟨j,hj⟩ := ht.hit a hx
    exact ⟨Fin.castAdd K j,by rw [join,Fin.append_left,hj]⟩
  · obtain ⟨j,hj⟩ := (mem_occupied q a).mp hq
    exact ⟨Fin.natAdd m j,by rw [join,Fin.append_right,seeds,hj]; rfl⟩

theorem join_payload (ht : Rep x (support x) t) (q : Requests p K) (a : Word p)
    (i : Fin (m+K)) (hi : (join t q i).1 = key a)
    (hfirst : ∀ j, (join t q j).1 = key a → i ≤ j) : (join t q i).2 = x a := by
  cases i using Fin.addCases with
  | left j =>
    rw [join,Fin.append_left] at hi ⊢
    exact (ht.value _ _ hi).2
  | right j =>
    rw [join,Fin.append_right]
    change 0 = x a
    by_contra hn
    obtain ⟨k,hk⟩ := ht.hit a ((mem_support x a).mpr (Ne.symm hn))
    have h := hfirst (Fin.castAdd K k) (by rw [join,Fin.append_left,hk])
    simp only [Fin.le_def,Fin.val_natAdd,Fin.val_castAdd] at h
    omega

theorem expand_exact (x : Modes p b) (q : Requests p K) (hm : (support x).card ≤ m) :
    expand (rows m x (support x)) q = rows (m+K) x (domain x q) := by
  let t := rows m x (support x)
  have ht : Rep x (support x) t := rows_rep m x _ hm
  let u := join t q
  obtain ⟨σ,e,ho,hs⟩ := sort_spec u
  have val (i : Fin (m+K)) (a : Word p) (hf : fresh (sort u) i = true)
      (hi : (sort u i).1 = key a) : (sort u i).2 = x a := by
    rw [e] at hi ⊢
    refine join_payload ht q a _ hi ?_
    intro j hj
    obtain ⟨k,rfl⟩ := σ.surjective j
    have ek : (sort u i).1 = (sort u k).1 := by rw [e,e]; exact hi.trans hj.symm
    refine hs i k ?_ ek
    by_contra! hki
    exact ((fresh_iff ho i).mp hf k hki).ne ek.symm
  refine finish x _ (clean (sort u)) ((domain_le x q).trans (Nat.add_le_add_right hm _))
    ?_ ?_ (clean_unique ho)
  · intro i
    rw [clean]
    split
    next hf =>
      rcases join_sound ht q (σ i) with he|⟨a,ha,he⟩
      · exact Or.inl ((e i).trans he)
      · have hi : (sort u i).1 = key a := by rw [e]; exact he
        exact Or.inr ⟨a,ha,Prod.ext hi (val i a hf hi)⟩
    next => exact Or.inl rfl
  · intro a ha
    obtain ⟨i,hi⟩ := join_hit ht q a ha
    obtain ⟨j,hf,hj⟩ := first_exists ho a ⟨σ.symm i,by rw [e,Equiv.apply_symm_apply]; exact hi⟩
    exact ⟨j,by rw [clean,if_pos hf]; exact Prod.ext hj (val j a hf hj)⟩

def dropZero (t : Table p b m) (i : Fin m) : Row p b :=
  if decide (0 < (t i).2) then t i else blank p b

def compress (t : Table p b m) : Table p b m := sort (dropZero t)

theorem drop_key (i : Fin m) (a : Word p) (hi : (dropZero t i).1 = key a) :
    (t i).1 = key a := by
  rw [dropZero] at hi
  split at hi
  · exact hi
  · exact ((key_lt a).ne hi.symm).elim

theorem compress_exact (x : Modes p b) (S : Finset (Word p)) (hs : S.card ≤ m)
    (hx : support x ⊆ S) : compress (rows m x S) = rows m x (support x) := by
  let t := rows m x S
  have ht : Rep x S t := rows_rep _ _ _ hs
  refine finish x _ (dropZero t) ((Finset.card_le_card hx).trans hs) ?_ ?_ ?_
  · intro i
    rw [dropZero]
    split
    next hf =>
      rcases ht.sound i with he|⟨a,ha,he⟩
      · exact Or.inl he
      · rw [he,decide_eq_true_eq] at hf
        exact Or.inr ⟨a,(mem_support x a).mpr (ne_of_gt hf),he⟩
    next => exact Or.inl rfl
  · intro a ha
    obtain ⟨i,hi⟩ := ht.hit a (hx ha)
    have pos : 0 < x a := lt_of_le_of_ne (Fin.zero_le _) ((mem_support x a).mp ha).symm
    exact ⟨i,by simp only [dropZero,hi,decide_eq_true_eq,if_pos pos]⟩
  · intro i j a hi hj
    exact ht.unique i j a (drop_key _ _ hi) (drop_key _ _ hj)

def clip (t : Table p b (m+K)) (i : Fin m) : Row p b := t (Fin.castAdd K i)

theorem clip_rows (x : Modes p b) (S : Finset (Word p)) :
    clip (m := m) (K := K) (rows (m+K) x S) = rows m x S := by
  funext i
  rfl

/-- The first row that would be discarded decides overflow. This comparison is
made on the union, so every possible change in selected labels preserves it. -/
def overflow (m K : ℕ) (t : Table p b (m+K)) : Bool :=
  if h : 0 < K then decide ((t ⟨m,by omega⟩).1 < stop p) else false

theorem overflow_rows (x : Modes p b) (S : Finset (Word p)) (hs : S.card ≤ m+K) :
    overflow m K (rows (m+K) x S) = decide (m < S.card) := by
  rw [overflow]
  split
  · by_cases h : m < S.card
    · simp only [rows,dif_pos h,decide_eq_true h,key_lt,decide_true]
    · simp only [rows,dif_neg h,blank,lt_self_iff_false,decide_false,decide_eq_false h]
  · exact (decide_eq_false (by omega : ¬ m < S.card)).symm

end FourierSchur.PulseSparse

end
end

-- Small Valid Tests
section

/-! # Lemma A.7. Local checks by pairs of small batches -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.SmallValid
open SparseLookup RoutingRecord

abbrev Data (k : ℕ) := Array k (size k)
abbrev Chunks (k r m : ℕ) := Fin r → Fin m → Fin k
variable {k r m : ℕ} (c : Chunks k r m)

def Covers : Prop := ∀ i, ∃ a j, c a j = i

def stamp (i : Fin k) : Tag (bits k) :=
  ⟨i.val,by
    rw [depth_eq]
    exact i.isLt.trans_le ((Nat.le_pow_clog (by decide : 1 < 2) k).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))⟩

theorem stamp_eq {i j : Fin k} : stamp i = stamp j ↔ i = j :=
  ⟨fun e => Fin.ext (congrArg (fun z : Tag (bits k) => z.val) e),congrArg _⟩

theorem stamp_lt {i j : Fin k} : stamp i < stamp j ↔ i < j := Iff.rfl

def table (u : Rule) (y : Data k) (a : Fin r) : Table (depth (bits k)) m :=
  fun l => (updateKey u (y (c a l)),stamp (c a l))

def query (x : Data k) (b : Fin r) : Arr (depth (bits k)) m :=
  fun i => key (x (c b i))

def report (u : Rule) (x y : Data k) (b a : Fin r) (i : Fin m) :=
  fetch (table c u y a) (query c x b) i

def result (u : Rule) (x y : Data k) (b a : Fin r) (i : Fin m) : Bool :=
  accept u (stamp (c b i)) (x (c b i)) (report c u x y b a i)

def Comb (u : Rule) (f : Fin r → Bool) : Prop :=
  match u with
  | .unique => ∀ a, f a = true
  | _ => ∃ a, f a = true

def Pass (u : Rule) (x y : Data k) : Prop :=
  ∀ b i, Comb u (fun a => result c u x y b a i)

theorem report_hit (u : Rule) (x y : Data k) (b a : Fin r) (i : Fin m) :
    (report c u x y b a i).1 = true ↔
      ∃ l, updateKey u (y (c a l)) = key (x (c b i)) :=
  fetch_hit _ _ _

theorem payload {u : Rule} {x y : Data k} {b a : Fin r} {i : Fin m}
    (hh : (report c u x y b a i).1 = true) :
    ∃ l, updateKey u (y (c a l)) = key (x (c b i)) ∧
      (report c u x y b a i).2 = stamp (c a l) := by
  rcases fetch_spec (table c u y a) (query c x b) i with ⟨he,_⟩|⟨l,hl,_,hr⟩
  · exact (Bool.false_ne_true (he.symm.trans hh)).elim
  exact ⟨l,hl,congrArg Prod.snd hr⟩

theorem pass_unique (hc : Covers c) (x : Data k) :
    Pass c .unique x x ↔ Function.Injective x := by
  constructor
  · intro h u v e
    obtain ⟨b,i,rfl⟩ := hc u
    obtain ⟨d,j,rfl⟩ := hc v
    have hh : (report c .unique x x b b i).1 = true :=
      (report_hit _ _ _ _ _ _ _).mpr ⟨i,rfl⟩
    have hr : report c .unique x x b b i = report c .unique x x d b j :=
      fetch_eq (q:=query c x b) (r:=query c x d) (i:=i) (j:=j) (d:=table c .unique x b)
        (congrArg key e) hh
    have hi : result c .unique x x b b i = true := h b i b
    have hj : result c .unique x x d b j = true := h d j b
    simp only [result,accept,← hr,hh,Bool.not_true,Bool.false_or,decide_eq_true_eq] at hi hj
    exact stamp_eq.mp (hi.symm.trans hj)
  intro h b i a
  by_cases hh : (report c .unique x x b a i).1 = true
  · obtain ⟨l,hl,he⟩ := payload c hh
    have hu : c a l = c b i := h (key_eq.mp hl)
    change result c .unique x x b a i = true
    simp [result,accept,hh,he,hu]
  change result c .unique x x b a i = true
  simp [result,accept,hh]

theorem pass_cover (hc : Covers c) (x y : Data k) :
    Pass c .cover x y ↔ ∀ i, ∃ j, y j = x i := by
  constructor
  · intro h u
    obtain ⟨b,i,rfl⟩ := hc u
    obtain ⟨a,ha⟩ := h b i
    obtain ⟨l,hk⟩ := (report_hit c .cover x y b a i).mp ha
    exact ⟨c a l,key_eq.mp hk⟩
  intro h b i
  obtain ⟨u,hu⟩ := h (c b i)
  obtain ⟨a,l,rfl⟩ := hc u
  exact ⟨a,(report_hit c .cover x y b a i).mpr ⟨l,key_eq.mpr hu⟩⟩

theorem pass_prev (hc : Covers c) (x : Data k) (hx : Function.Injective x) (z : Bool) :
    Pass c (.prev z) x x ↔
    ∀ i, edge z (x i) = 0 ∨ ∃ j < i, Prev z (x j) (x i) := by
  constructor
  · intro h u
    obtain ⟨b,i,rfl⟩ := hc u
    obtain ⟨a,ha⟩ := h b i
    by_cases he : edge z (x (c b i)) = 0
    · exact Or.inl he
    have hp : (report c (.prev z) x x b a i).1 = true ∧
        (report c (.prev z) x x b a i).2 < stamp (c b i) := by
      simpa [result,accept,he] using ha
    obtain ⟨l,hk,hl⟩ := payload c hp.1
    exact Or.inr ⟨c a l,stamp_lt.mp (hl ▸ hp.2),(shifted_eq he).mp (key_eq.mp hk)⟩
  intro h b i
  by_cases he : edge z (x (c b i)) = 0
  · refine ⟨b,?_⟩
    simp [result,accept,he]
  obtain ⟨v,hv,hp⟩ := (h _).resolve_left he
  obtain ⟨a,l,rfl⟩ := hc v
  have hh : (report c (.prev z) x x b a i).1 = true :=
    (report_hit c _ _ _ _ _ _).mpr ⟨l,key_eq.mpr ((shifted_eq he).mpr hp)⟩
  obtain ⟨j,hk,hj⟩ := payload c hh
  have hu := (shifted_eq he).mp (key_eq.mp hk)
  have hjl : c a j = c a l := by
    apply hx
    cases z <;> simp [Prev] at hp hu <;> apply Prod.ext <;> omega
  refine ⟨a,?_⟩
  simp [result,accept,he,hh,hj,hjl,stamp_lt,hv]

end FourierSchur.SmallValid

end
end

-- Sparse Inverse
section

/-! # Lemma 4.3. Recover swap destinations from image lists

On each right child, form the successor table and double its stride d
times. This recovers the left child's images by a final batched lookup.
Recursive subcalls use the two recovered lists once each.
-/
set_option autoImplicit false
noncomputable section
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingRecord
open FourierSchur.Fisher FourierSchur.SparseLookup
namespace FourierSchur.SparseInverse

variable {X A : Type} [Encoding A] {u : X → A} {w d l : ℕ}

theorem pair_zero {B C : Type} [Encoding B] [Encoding C] {v : X → B} {z : X → C}
    {s : ℕ} (h : From u v s) (g : From u z 0) :
    From u (fun x => (v x,z x)) s := by
  simpa only [Nat.add_zero] using h.pair g

theorem stride_le (d z : ℕ) : 2+d*z+z ≤ 2+(d+1)*z := by
  rw [Nat.succ_mul,Nat.add_assoc]

def jumps (t : Word w → Word w) (l d j : ℕ) (i : Fin (2^d)) : Word w × Word w :=
  let v := addr w (l+i.val)
  (v,(step t l d)^[2^j] v)

theorem batch (t : X → Word w → Word w) (l d j : ℕ) (q : X → Arr w (2^d))
    (hl : l+2^d ≤ 2^w) (hd : From u (fun x => jumps (t x) l d j) 0)
    (hq : From u q 0) :
    From u (fun x i => (step (t x) l d)^[2^j] (q x i)) ((2^d+2^d)*rate w) :=
  SparseLookup.lookup (fun x => (step (t x) l d)^[2^j]) (by omega)
    hd hq (fun _ _ => rfl) (fun x => step_miss (t x) l d (2^j))

theorem jump_cost (t : X → Word w → Word w) (l d j : ℕ) (hl : l+2^d ≤ 2^w) :
    From (fun x => images (t x) l d) (fun x => jumps (t x) l d j)
      (2 + j*((2^d+2^d)*rate w)) := by
  induction j with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    have h := From.self (fun x => ((fun i : Fin (2^d) => addr w (l+i.val)), images (t x) l d))
    refine from_eq (((SparseForward.const _ l d w).pair
      (From.self (fun x => images (t x) l d))).trans (SparseForward.zip h.fst h.snd)) ?_
    intro x
    funext i
    simp only [jumps,pow_zero,Function.iterate_one,step_hit _ _ _ hl]
  | succ j ih =>
    have h := From.self (fun x => jumps (t x) l d j)
    let q := fun x i => (jumps (t x) l d j i).2
    have g := batch t l d j q hl h (SparseForward.second h)
    let r := fun x i => (step (t x) l d)^[2^j] (q x i)
    have p := From.self (fun x => ((fun i => (jumps (t x) l d j i).1),r x))
    have hp := SparseForward.zip p.fst p.snd
    have hh := SparseForward.tail (ih.trans (SparseForward.uncharged (SparseForward.first h) g)) hp
    refine from_eq (hh.weaken (stride_le j _)) ?_
    intro x
    funext i
    simp only [r,q,jumps,pow_succ 2 j,mul_two,Function.iterate_add_apply]

def parentLeft (t : Word w → Word w) (l d : ℕ) (i : Fin (2^d)) : Word w :=
  images t l (d+1) ⟨i.val,by rw [pow_succ,mul_two]; omega⟩

theorem children (t : X → Word w → Word w) (ht : ∀ x, Valid (t x)) (l d : ℕ)
    (hl : l+2^(d+1) ≤ 2^w) :
    From (fun x => images (t x) l (d+1))
      (fun x => (images (t x) l d,images (t x) (l+2^d) d))
      (2 + (d+1)*((2^d+2^d)*rate w)) := by
  have hs : l+2^d+2^d ≤ 2^w := by rw [pow_succ,mul_two] at hl; omega
  let p := fun x => images (t x) l (d+1)
  have hp := From.self p
  have hr : From p (fun x => images (t x) (l+2^d) d) 0 := by
    apply From.wires
    intro i
    refine from_eq (hp.get (⟨2^d+i.val,by rw [pow_succ,mul_two]; omega⟩ :
      Fin (2^(d+1)))) (fun x => (right_image (t x) l d (ht x) hl i).symm)
  have hj := SparseForward.head hr (jump_cost t (l+2^d) d d hs)
  let v := fun x => (p x,jumps (t x) (l+2^d) d d)
  have hv := From.self v
  have hq : From v (fun x => parentLeft (t x) l d) 0 := by
    apply From.wires
    intro i
    exact hv.fst.get (⟨i.val,by rw [pow_succ,mul_two]; omega⟩ : Fin (2^(d+1)))
  have hb := batch t (l+2^d) d d _ hs hv.snd hq
  have hc := (SparseForward.uncharged hp hj).trans hb
  have hh := pair_zero hc hr
  refine from_eq (hh.weaken (stride_le d _)) ?_
  intro x
  exact Prod.ext (funext fun i => (left_image (t x) l d (ht x) hl i).symm) rfl

theorem digits (t : X → Word w → Word w) (l d : ℕ) :
    From (fun x => (digit (t x) l d,digit (t x) (l+2^d) d))
      (fun x => digit (t x) l (d+1)) 0 := by
  have h := From.self (fun x => (digit (t x) l d,digit (t x) (l+2^d) d))
  apply From.wires
  intro i
  by_cases hi : i.val < 2^d
  · exact h.fst.get ⟨i.val,hi⟩
  · have hlim := i.isLt
    have hlim' : i.val < 2^d+2^d := hlim.trans_eq (by rw [pow_succ,mul_two])
    refine from_eq (h.snd.get (⟨i.val-2^d,by omega⟩ : Fin (2^d))) ?_
    intro x
    change t x (addr w (l+2^d+(i.val-2^d))) = t x (addr w (l+i.val))
    rw [show l+2^d+(i.val-2^d) = l+i.val by omega]

def charge (w d : ℕ) := 2*2^d*(d+1)^2*rate w

theorem split_bound (w d : ℕ) :
    2+(d+1)*((2^d+2^d)*rate w) + (charge w d + charge w d) ≤ charge w (d+1) := by
  have h : 1 ≤ 2^d * rate w := Nat.mul_le_mul
    (show 1 ≤ 2^d from Nat.succ_le_of_lt (by positivity)) (rate_pos w)
  unfold charge
  rw [pow_succ 2 d]
  nlinarith only [h,Nat.zero_le (d*2^d*rate w)]

theorem decode (t : X → Word w → Word w) (ht : ∀ x, Valid (t x)) (l d : ℕ)
    (hl : l+2^d ≤ 2^w) :
    From (fun x => images (t x) l d) (fun x => digit (t x) l d) (charge w d) := by
  induction d generalizing l with
  | zero =>
    simp only [images_leaf]
    exact (From.self _).weaken (Nat.zero_le _)
  | succ d ih =>
    have h := children t ht l d hl
    rw [pow_succ,mul_two,← Nat.add_assoc] at hl
    have p := From.self (fun x => (images (t x) l d,images (t x) (l+2^d) d))
    have ha := SparseForward.head p.fst (ih l ((Nat.le_add_right _ _).trans hl))
    have hb := SparseForward.head p.snd (ih (l+2^d) hl)
    exact SparseForward.tail ((h.trans (ha.pair hb)).weaken (split_bound w d)) (digits t l d)

theorem inverse (t : X → Word w → Word w) (ht : ∀ x, Valid (t x)) :
    From (fun x i => block (t x) 0 (2^w) i) t (charge w w) := by
  have h := decode t ht 0 w (by omega)
  have ha : (fun x => images (t x) 0 w) = fun x i => block (t x) 0 (2^w) i := by
    funext x i
    simp only [images,Nat.zero_add,addr_id]
  have hb : (fun x => digit (t x) 0 w) = t := by
    funext x i
    simp only [digit,Nat.zero_add,addr_id]
  rwa [ha,hb] at h

end FourierSchur.SparseInverse

end
end

-- Tensor Pair Wire Zip
section

/-! # Section 8. Reversible conversion between paired and single symbols -/
set_option autoImplicit false
set_option maxHeartbeats 180000
noncomputable section
namespace FourierSchur.TensorPairWire
open BitCircuit RoutingCircuit NandCompiler
open GateBounds (bits)
variable {l a : ℕ}

def zip (p : Letters l a) (i : Fin l) := (p.1 i,p.2 i)
def joinSymbols (p : Letters l a) (i : Fin l) := finProdFinEquiv (p.1 i,p.2 i)

theorem zip_cost : From (fun p : Letters l a => p) zip 0 := by
  have h := From.self (fun p : Letters l a => p)
  exact From.wires fun i => (h.fst.get i).pair (h.snd.get i)

theorem unzip_cost : From (@zip l a) (fun p => p) 0 := by
  have h := From.self (@zip l a)
  exact (From.wires (fun i => (h.get i).fst)).pair (From.wires (fun i => (h.get i).snd))

end FourierSchur.TensorPairWire

end
end

-- Refine Match Coherent
section

/-! # Theorem 4.2. Error for arbitrary coherent inputs and approximate key amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped InnerProductSpace Classical
namespace FourierSchur.RefineMatch
open RefineCode Tableaux Finset RefineKeys Model BitCircuit NandCompiler
variable {n d : ℕ}

theorem column_error (l : Label n d) (L : ℕ) (f g : Keys n (4*L) → ℂ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hf : ∑ K, ‖f K - (Real.sqrt (weight (sites l) K):ℂ)‖^2 ≤ δ^2)
    (hg : ∑ K, ‖g K - (Real.sqrt (weight (consecutive l) K):ℂ)‖^2 ≤ δ^2) :
    ‖byKeys l f - byRef l g‖ ≤ (n:ℝ)/((2:ℝ)^L)^2 + 2*δ := by
  let u := fun K : Keys n (4*L) => (Real.sqrt (weight (sites l) K):ℂ)
  let v := fun K : Keys n (4*L) => (Real.sqrt (weight (consecutive l) K):ℂ)
  have h₁ : ‖byKeys l f - byKeys l u‖ ≤ δ := by
    apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
    rw [byKeys_diff]
    exact hf
  have h₂ : ‖byRef l v - byRef l g‖ ≤ δ := by
    rw [norm_sub_rev]
    apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
    rw [byRef_diff]
    exact hg
  have h₃ : ‖byKeys l u - byRef l v‖ ≤ (n:ℝ)/((2:ℝ)^L)^2 := distance l L
  have tri {w : ℕ} (a b c : Space w) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
    simpa only [dist_eq_norm] using dist_triangle a b c
  calc
    _ ≤ ‖byKeys l f - byKeys l u‖ + ‖byKeys l u - byRef l g‖ := tri _ _ _
    _ ≤ δ + (‖byKeys l u - byRef l v‖ + ‖byRef l v - byRef l g‖) :=
      add_le_add h₁ (tri _ _ _)
    _ ≤ _ := by linarith

theorem coherent (L : ℕ) (f g : Label n d → Keys n (4*L) → ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hf : ∀ l, ∑ K, ‖f l K - (Real.sqrt (weight (sites l) K):ℂ)‖^2 ≤ δ^2)
    (hg : ∀ l, ∑ K, ‖g l K - (Real.sqrt (weight (consecutive l) K):ℂ)‖^2 ≤ δ^2)
    (ψ : Label n d → ℂ) :
    ‖(∑ l, ψ l • ∑ K, f l K • ket (code (sorted l K))) -
      (∑ l, ψ l • ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2).coeff T:ℂ) •
        ∑ K, g l K • ket (code (data l,K,tab T)))‖ ≤
      ((n:ℝ)/((2:ℝ)^L)^2 + 2*δ) * ‖WithLp.toLp 2 ψ‖ := by
  let e := fun l => byKeys l (f l) - byRef l (g l)
  have ho : ∀ l r, l ≠ r → ⟪ψ l • e l,ψ r • e r⟫_ℂ = 0 := by
    intro l r h
    rw [inner_smul_left,inner_smul_right]
    rw [show ⟪e l,e r⟫_ℂ = 0 from columns_sep h _ _ _ _,mul_zero,mul_zero]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← sum_sub_distrib]
  simp only [← smul_sub]
  change ‖∑ l, ψ l • e l‖^2 ≤ _
  rw [UniformDigit.pythagoras _ ho,mul_pow,PiLp.norm_sq_eq_of_L2,mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [norm_smul,mul_pow,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_left₀ (norm_nonneg _) (column_error l L _ _ δ hδ (hf l) (hg l)) _

end FourierSchur.RefineMatch

end
end

-- Uniform Digit Isometry
section

/-! # Physical isometric implementation and erasure of a uniform digit -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.UniformDigitIsometry
open Model NandCompiler UniformDigitCore UniformDigitPhase UniformDigit UniformDigitClean
open UniformDigitCoin (join_eq)
open RoutingRecord (Word)
open scoped InnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {n w m : ℕ}

/-- Isometric extension of prescribed orthonormal columns. -/
def extendCols (A : I → Space n)
    (hA : ∀ i j, ⟪A i,A j⟫_ℂ = if i=j then 1 else 0) :
    EuclideanSpace ℂ I →ₗᵢ[ℂ] Space n where
  toFun β := ∑ i, β i • A i
  map_add' := by
    intro x y
    simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.smul_sum,smul_smul]
  norm_map' := by
    intro β
    have ho : ∀ i j, i ≠ j → ⟪β i • A i, β j • A j⟫_ℂ = 0 := by
      intro i j he
      rw [inner_smul_left,inner_smul_right,hA,if_neg he,mul_zero,mul_zero]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖∑ i, β i • A i‖^2 = _
    rw [pythagoras _ ho,PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ => by
      rw [norm_smul,mul_pow,← inner_self_eq_norm_sq (𝕜 := ℂ) (A i),hA,if_pos rfl]
      simp

theorem init_inner (x y : Word w) :
    ⟪init x m, init y m⟫_ℂ = if x = y then 1 else 0 := by
  rw [init,init,ket_read]
  simp [ket,key,join_eq,(bits_bijective w).1.eq_iff]

theorem target_inner (x y : Word w) :
    ⟪target x m, target y m⟫_ℂ = if x = y then 1 else 0 := by
  obtain ⟨f,_,ef⟩ := width w m
  have et (z : Word w) : run f (target z m) = ideal z m := by
    rw [target,ideal,map_smul,map_sum]
    simp only [ef,spot,tag]
  rw [← LinearIsometryEquiv.inner_map_map (run f),et,et,ideal_inner]

def before (w m : ℕ) : EuclideanSpace ℂ (Word w) →ₗᵢ[ℂ] Space (size w m) :=
  extendCols (fun x => init x m) init_inner

def after (w m : ℕ) : EuclideanSpace ℂ (Word w) →ₗᵢ[ℂ] Space (size w m) :=
  extendCols (fun x => target x m) target_inner

/-- A general interface for the same diagonal-overlap argument in the
physical gate model. -/
theorem implement (c : Circuit n) (A B : I → Space n) (ρ : I → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hA : ∀ i j, ⟪A i,A j⟫_ℂ = if i=j then 1 else 0)
    (hB : ∀ i j, ⟪B i,B j⟫_ℂ = if i=j then 1 else 0)
    (hAB : ∀ i j, ⟪B i,run c (A j)⟫_ℂ = if i=j then (ρ i : ℂ) else 0)
    (hρ : ∀ i, 1 - δ^2/2 ≤ ρ i) :
    Implements c (extendCols A hA) (extendCols B hB) δ := by
  intro β hβ
  change ‖run c (∑ i, β i • A i) - (∑ i, β i • B i)‖ ≤ δ
  simp only [map_sum,map_smul]
  have he := UniformDigitError.coherent (fun i => run c (A i)) B ρ δ hδ
    (fun i j => by rw [LinearIsometryEquiv.inner_map_map,hA]) hB hAB hρ β
  change _ ≤ δ * ‖β‖ at he
  rwa [hβ,mul_one] at he

theorem zero_width (m : ℕ) : before 0 m = after 0 m := by
  have he (x : Word 0) : target x m = init x m := by
    have hx : x = 0 := Fin.ext (by simp)
    subst x
    have h0 : Finset.Iic (0 : Word 0) = {0} := by ext i; simp
    simp [target,init,h0]
  apply LinearIsometry.ext
  intro β
  change (∑ x, β x • init x m) = ∑ x, β x • target x m
  simp only [he]

theorem prepare (w b : ℕ) :
    Within (before w (steps b)) (after w (steps b)) (↑(cost w b + 14*w)) (((2:ℝ)^b)⁻¹^8) := by
  by_cases hw : 0 < w
  · obtain ⟨c,hc,ec⟩ := UniformDigitClean.clean w b hw
    refine ⟨c,by exact_mod_cast hc,?_⟩
    intro β hβ
    have he := ec β
    change _ ≤ ((2:ℝ)^b)⁻¹ ^ 8 * ‖β‖ at he
    rw [hβ,mul_one] at he
    exact he
  · rw [show w = 0 by omega,zero_width]
    exact (Within.refl _).mono (by positivity) (by positivity)

theorem erase (w b : ℕ) :
    Within (after w (steps b)) (before w (steps b)) (↑(cost w b + 14*w)) (((2:ℝ)^b)⁻¹^8) :=
  (prepare w b).reverse

def C : ℕ := 200000 * 18^6 * 32^8 + 14

theorem cost_le {w b : ℕ} (hw : w ≤ b) :
    cost w b + 14*w ≤ C * (b+1)^14 := by
  have h₁ : w+16*b+2 ≤ 18*(b+1) := by omega
  have h₂ : 2*(16*b+1) ≤ 32*(b+1) := by omega
  have h₃ : w ≤ (b+1)^14 := by
    exact (show w ≤ b+1 by omega).trans (Nat.le_self_pow (by decide) _)
  unfold cost
  calc
    _ ≤ 200000 * (18*(b+1))^6 * (32*(b+1))^8 + 14*(b+1)^14 := by gcongr
    _ = _ := by unfold C; ring

theorem bounded (n b : ℕ) (hn : n ≤ 2^b) :
    let w := Nat.clog 2 n
    size w (steps b) ≤ 19*b+1 ∧
      Within (before w (steps b)) (after w (steps b))
        ((C * (b+1)^14 : ℕ) : ℝ) (((2:ℝ)^b)⁻¹^8) := by
  have hw : Nat.clog 2 n ≤ b := Nat.clog_le_of_le_pow hn
  have ht : steps b ≤ 16*b+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := 16*b+1)).le
  dsimp only [size]
  refine ⟨by omega,(prepare (Nat.clog 2 n) b).mono ?_ le_rfl⟩
  exact_mod_cast cost_le hw

end FourierSchur.UniformDigitIsometry

end
end

-- Design SK
section

/-! # Lemma 7.3. Polynomial-length even words for an ordered two-qubit gate -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.DesignSK
open Model DesignLocal

theorem depth {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ n : ℕ, scale n ^ 2 ≤ δ ∧ (13:ℝ)^n ≤ (δ⁻¹)^2 := by
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one hδ hδ'
    (show (0:ℝ) < 1/4 by norm_num) (by norm_num)
  refine ⟨n,?_,?_⟩
  · refine le_trans ?_ hn.le
    rw [scale,mul_pow,← pow_mul,mul_comm n, pow_mul,pow_succ' (1/4:ℝ) n]
    rw [show (1/2:ℝ)^2 = 1/4 by norm_num]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · have h : (4:ℝ)^n ≤ δ⁻¹ := by
      have hi := (inv_le_inv₀ (by positivity) hδ).mpr hn'
      simpa only [inv_pow,one_div,inv_inv] using hi
    calc
      _ ≤ (4^2:ℝ)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = ((4:ℝ)^n)^2 := by rw [← pow_mul,mul_comm, pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h _

variable {I : Type*} (S : I → UnitaryOn 2)

theorem quadratic (hs : ∀ i, special (S i)) (hc : closed S) (hd : dense S) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ K : ℕ, (K:ℝ) ≤ C*(δ⁻¹)^2 ∧ EvenCover S K δ := by
  obtain ⟨k,hk⟩ := seed (pair S) (pair_dense S hc hd) (pow_pos (scale_pos 0) 2)
  refine ⟨(k:ℝ)+1,by positivity,fun δ hδ hδ' => ?_⟩
  obtain ⟨n,hn,hb⟩ := depth hδ hδ'
  refine ⟨13^n*k,?_,fun V hV => ?_⟩
  · rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    exact mul_le_mul (by linarith) hb (by positivity) (by positivity)
  obtain ⟨w,hw,ew⟩ := iterate (pair S) (pair_special S hs) (pair_closed S hc) hk n V hV
  exact ⟨w,hw,norm hδ.le fun x hx => (ew x hx).trans hn⟩

theorem cover (hdet : ∀ i, LinearMap.det (S i).toLinearEquiv.toLinearMap = 1)
    (hinv : ∀ i, ∃ j, S j = (S i)⁻¹)
    (hdense : ∀ V : UnitaryOn 2, LinearMap.det V.toLinearEquiv.toLinearMap = 1 →
      ∀ δ : ℝ, 0 < δ → ∃ w : List I, ‖difference V (w.map S).prod‖ ≤ δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ K : ℕ, (K:ℝ) ≤ C*(δ⁻¹)^6 ∧ EvenCover S K δ := by
  obtain ⟨C,hC,h⟩ := quadratic S hdet hinv hdense
  refine ⟨C,hC,fun δ hδ hδ' => ?_⟩
  obtain ⟨k,hk,ek⟩ := h δ hδ hδ'
  exact ⟨k,hk.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_inv_iff₀.mpr ⟨hδ,hδ'⟩) (by decide)) hC.le),ek⟩

end FourierSchur.DesignSK

end
end

-- Effective Library Loop
section

/-!
# Iteration with a polynomial bound on intermediate tape lengths
The counter is a separate unary prefix on the wrapper's input.
Each invocation runs its own complete finite stack machine.
-/

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FourierSchur.EffectiveLibraryLoop
open Computability Turing Model.Generation EffectiveLibraryFrame EffectiveLibraryJoin
open EffectiveLibraryTime
open EffectiveLibraryOutput (extend_time poly_mono)
open Polynomial

def unary (k : ℕ) : Tape := List.replicate k (.bit false)

theorem unary_length (k : ℕ) : (unary k).length = k := by simp [unary]

theorem unary_succ (k : ℕ) : unary (k+1) = Γ'.bit false :: unary k := by
  exact List.replicate_succ

theorem unary_add (m n : ℕ) : unary (m+n) = unary m ++ unary n := by
  induction m with
  | zero => simp [unary]
  | succ m ih => rw [Nat.succ_add,unary_succ,ih,unary_succ,List.cons_append]

variable (A B : Machine)

def countBank (r : ℕ) := ins B (unary r)

def call : Frame A.tm (alphabet A B) (Mode A B) (State A B) :=
  { left A B with label := fun l => match l with
    | some v => .inl v
    | none => .inr (.inr .first) }

def memory (r : ℕ) : Storage (call A B) :=
  let s := storeL A B (countBank B r)
  ⟨s.store,s.at_index,s.update⟩

def running : Mode A B → Cmd A B
  | .inl l => (call A B).translate (A.tm.m l)
  | .inr (.inl _) => .halt
  | .inr (.inr .start) => .pop (.inr (.inr false))
      (fun _ a => (A.tm.initialState,B.tm.initialState,a))
      (.branch (fun v => decide (v.2.2 = some (.bit false)))
        (.push (.inr (.inl B.tm.k₀)) (fun _ => B.inputAlphabet.symm (.bit false)) (loop A B .start))
        (loop A B .finish))
  | .inr (.inr .finish) => takeOne A B (.inr (.inl B.tm.k₀)) B.inputAlphabet (loop A B .copy)
      (.load (fun _ => idle A B) .halt)
  | .inr (.inr .copy) => takeOne A B (.inr (.inr false)) id
      (.push (.inr (.inr true)) (current A B) (loop A B .copy)) (loop A B .strip)
  | .inr (.inr .strip) => takeOne A B (.inr (.inr true)) id
      (.push (.inl A.tm.k₀) (fun v => A.inputAlphabet.symm (current A B v))
        (loop A B .strip)) (jump A B (.inl A.tm.main))
  | .inr (.inr .first) => takeOne A B (.inl A.tm.k₁) A.outputAlphabet
      (.push (.inr (.inr true)) (current A B) (loop A B .first)) (loop A B .second)
  | .inr (.inr .second) => takeOne A B (.inr (.inr true)) id
      (.push (.inr (.inr false)) (current A B) (loop A B .second)) (loop A B .finish)

def main : FinTM2 :=
  { machine A B 0 0 [] with k₁ := .inr (.inr false), m := running A B }

def repeater : Machine where
  tm := main A B
  inputAlphabet := Equiv.refl Γ'
  outputAlphabet := Equiv.refl Γ'

theorem finite (hA : ∀ i, Finite (A.tm.Γ i)) (hB : ∀ i, Finite (B.tm.Γ i)) :
    ∀ k, Finite ((repeater A B).tm.Γ k) := by
  exact joined_finite _ _ hA hB 0 0 []

abbrev steps := Runs (TM2.step (running A B))

variable (r : ℕ)

def stage (o : Op) (x y : Tape) : Cfg A B := atOp A B o (blank _) (countBank B r) x y

def feed (x y : Tape) : Cfg A B := atOp A B .strip (ins A y) (countBank B r) [] x

def start (x : Tape) : Cfg A B :=
  ⟨some (.inl A.tm.main),idle A B,banks A B (ins A x) (countBank B r) [] []⟩

def collect (x y : Tape) : Cfg A B := atOp A B .first (outs A x) (countBank B r) [] y

def stop (x : Tape) : Cfg A B := ⟨none,idle A B,banks A B (blank _) (blank _) x []⟩

theorem load (k : ℕ) (x : Tape) :
    steps A B (k+1) (stage A B r .start (unary k ++ .comma :: x) [])
      (stage A B (k+r) .finish x []) := by
  induction k generalizing r with
  | zero =>
    rw [Nat.zero_add r]
    apply Runs.step
    rw [stage,atOp,TM2.step,running,TM2.stepAux,updateX]; rfl
  | succ k ih =>
    have h : steps A B 1 (stage A B r .start (unary (k+1) ++ .comma :: x) [])
        (stage A B (r+1) .start (unary k ++ .comma :: x) []) := by
      apply Runs.step
      rw [unary_succ,List.cons_append,stage,atOp,TM2.step,running,TM2.stepAux,updateX]
      change some (TM2.stepAux
        (.push (.inr (.inl B.tm.k₀)) (fun _ => B.inputAlphabet.symm (.bit false)) (loop A B .start))
        (A.tm.initialState,B.tm.initialState,some (.bit false))
        (banks A B (blank _) (countBank B r) (unary k ++ .comma :: x) [])) = _
      rw [TM2.stepAux,updateR]
      simp only [banks,countBank,ins,single_get,single_update,stage,atOp,unary_succ,List.map_cons]
      rfl
    rw [Nat.add_comm (k+1) 1,show k+1+r = k+(r+1) by omega]
    exact h.trans (ih _)

theorem check (x : Tape) :
    steps A B 1 (stage A B (r+1) .finish x []) (stage A B r .copy x []) := by
  apply Runs.step
  rw [stage,atOp,TM2.step,running,takeOne,TM2.stepAux,updateR]
  simp only [banks,countBank,ins,unary_succ,List.map_cons,single_get,single_update,
    List.head?_cons,List.tail_cons,Option.map_some,Equiv.apply_symm_apply]
  rfl

theorem exit (x : Tape) : steps A B 1 (stage A B 0 .finish x []) (stop A B x) := by
  apply Runs.step
  rw [stage,atOp,TM2.step,running,takeOne,TM2.stepAux,updateR]
  simp only [banks,countBank,ins,unary,List.replicate_zero,List.map_nil,single_get,
    single_update,List.tail_nil]
  rw [single_nil]; rfl

theorem enter (x y : Tape) :
    steps A B (x.length+1) (stage A B r .copy x y) (feed A B r (x.reverse ++ y) []) := by
  induction x generalizing y with
  | nil =>
    apply Runs.step
    rw [stage,atOp,TM2.step,running,takeOne,TM2.stepAux,updateX,feed,ins_nil]
    rfl
  | cons a x ih =>
    have h : steps A B 1 (stage A B r .copy (a::x) y) (stage A B r .copy x (a::y)) := by
      apply Runs.step
      rw [stage,atOp,TM2.step,running,takeOne,TM2.stepAux,updateX]
      change some (TM2.stepAux (.push (.inr (.inr true)) (current A B) (loop A B .copy))
        (A.tm.initialState,B.tm.initialState,some a) (banks A B (blank _) (countBank B r) x y)) = _
      rw [TM2.stepAux,updateY]; rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm (x.length+1)]
    exact h.trans (ih _)

theorem inputA (x y : Tape) :
    steps A B (x.length+1) (feed A B r x y) (start A B r (x.reverse ++ y)) := by
  induction x generalizing y with
  | nil =>
    apply Runs.step
    rw [feed,atOp,TM2.step,running,takeOne,TM2.stepAux,updateY]
    rfl
  | cons a x ih =>
    have h : steps A B 1 (feed A B r (a::x) y) (feed A B r x (a::y)) := by
      apply Runs.step
      rw [feed,atOp,TM2.step,running,takeOne,TM2.stepAux,updateY]
      change some (TM2.stepAux
        (.push (.inl A.tm.k₀) (fun v => A.inputAlphabet.symm (current A B v))
          (loop A B .strip)) (A.tm.initialState,B.tm.initialState,some a)
            (banks A B (ins A y) (countBank B r) [] x)) = _
      rw [TM2.stepAux,updateL]
      simp only [banks,ins,single_get,single_update]
      rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm (x.length+1)]
    exact h.trans (ih _)

theorem runA {x y : Tape} {p : ℕ} (ha : Prints A x y p) :
    steps A B p (start A B r x) (collect A B r y []) := by
  have h := (call A B).simulate (memory A B r) (running A B)
    (fun _ => rfl) (b:=p) (u:=initList A.tm (x.map A.inputAlphabet.symm))
    (v:=haltList A.tm (y.map A.outputAlphabet.symm)) ha
  simp only [Frame.embed,init_stack,halt_stack] at h
  exact h

theorem outputA (u x : Tape) :
    steps A B (u.length+1) (collect A B r u x) (stage A B r .second [] (u.reverse ++ x)) := by
  induction u generalizing x with
  | nil =>
    apply Runs.step
    rw [collect,atOp,TM2.step,running,takeOne,TM2.stepAux,updateL]
    simp only [outs,banks,single_get,single_update,List.map_nil,List.tail_nil]
    rw [single_nil]; rfl
  | cons a u ih =>
    have h : steps A B 1 (collect A B r (a::u) x) (collect A B r u (a::x)) := by
      apply Runs.step
      rw [collect,atOp,TM2.step,running,takeOne,TM2.stepAux,updateL]
      simp only [banks,outs,single_get,single_update,List.map_cons,List.tail_cons,
        List.head?_cons,Option.map_some,Equiv.apply_symm_apply]
      change some (TM2.stepAux (.push (.inr (.inr true)) (current A B) (loop A B .first))
        (A.tm.initialState,B.tm.initialState,some a)
        (banks A B (outs A u) (countBank B r) [] x)) = _
      rw [TM2.stepAux,updateY]
      rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm (u.length+1)]
    exact h.trans (ih _)

theorem deliver_output (x y : Tape) :
    steps A B (y.length+1) (stage A B r .second x y) (stage A B r .finish (y.reverse ++ x) []) := by
  induction y generalizing x with
  | nil =>
    apply Runs.step
    rw [stage,atOp,TM2.step,running,takeOne,TM2.stepAux,updateY]; rfl
  | cons a y ih =>
    have h : steps A B 1 (stage A B r .second x (a::y)) (stage A B r .second (a::x) y) := by
      apply Runs.step
      rw [stage,atOp,TM2.step,running,takeOne,TM2.stepAux,updateY]
      change some (TM2.stepAux (.push (.inr (.inr false)) (current A B) (loop A B .second))
        (A.tm.initialState,B.tm.initialState,some a) (banks A B (blank _) (countBank B r) x y)) = _
      rw [TM2.stepAux,updateX]; rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm (y.length+1)]
    exact h.trans (ih _)

theorem cycle {x y : Tape} {p : ℕ} (ha : Prints A x y p) :
    steps A B (p+2*(x.length+y.length)+5)
      (stage A B (r+1) .finish x []) (stage A B r .finish y []) := by
  have h₁ := enter A B r x []
  have h₂ := inputA A B r x.reverse []
  have h₃ := outputA A B r y []
  have h₄ := deliver_output A B r [] y.reverse
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h₁ h₂ h₃ h₄
  have ht := ((check A B r x).trans h₁).trans h₂
  exact ((ht.trans (runA A B r ha)).trans (h₃.trans h₄)).mono (by omega)

theorem repeat_steps (f : Tape → Tape) (x : Tape) (b p : ℕ)
    (hp : ∀ i < r, Prints A (f^[i] x) (f^[i+1] x) p)
    (hb : ∀ i ≤ r, (f^[i] x).length ≤ b) :
    steps A B (r * (p + 4*b + 5) + 1)
      (stage A B r .finish x []) (stop A B (f^[r] x)) := by
  induction r generalizing x with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add,Function.iterate_zero_apply]
    exact exit A B x
  | succ r ih =>
    have h₀ := hp 0 (by omega)
    have h₁ := cycle A B r h₀
    have h₂ := ih (f x) (fun i hi => hp (i+1) (by omega)) (fun i hi => hb (i+1) (by omega))
    have ha := hb 0 (by omega)
    have hc := hb 1 (by omega)
    apply (h₁.trans h₂).mono
    rw [show (r+1)*(p+4*b+5) = r*(p+4*b+5) + (p+4*b+5) by ring]
    change (f^[0+1] x).length ≤ b at hc
    omega

theorem evaluate (f : Tape → Tape) (x : Tape) (b p : ℕ)
    (hp : ∀ i < r, Prints A (f^[i] x) (f^[i+1] x) p)
    (hb : ∀ i ≤ r, (f^[i] x).length ≤ b) :
    Prints (repeater A B) (unary r ++ .comma :: x) (f^[r] x)
      (r+1+(r * (p+4*b+5)+1)) := by
  let input := unary r ++ Γ'.comma :: x
  let out := f^[r] x
  have hi : (initList (main A B) input : Cfg A B) = stage A B 0 .start input [] := by
    rw [stage,countBank,show unary 0 = [] from rfl,ins_nil]
    exact initial A B 0 0 [] input
  have he : (haltList (main A B) out : Cfg A B) = stop A B out := by
    have h : (haltList (main A B) out : Cfg A B).stk = banks A B (blank _) (blank _) out [] := by
      funext i
      rcases i with i|i|(_|_) <;> rfl
    exact congrArg (fun s => (⟨none,idle A B,s⟩ : Cfg A B)) h
  change steps A B _ (initList (main A B) (input.map (id : Γ' → Γ')))
    (haltList (main A B) (out.map (id : Γ' → Γ')))
  rw [List.map_id,List.map_id,hi,he]
  exact (load A B 0 r x).trans (repeat_steps A B r f x b p hp hb)

variable {ι : Type} {w : ι → ℕ} {x y : ι → Tape} {k : ι → ℕ}

/-- The loop body is a single polynomial-time program, reused for every
iteration. Its intermediate outputs must have polynomial length. -/
theorem bounded_iterate (hk : Writes w x (fun i => unary (k i))) (hy : Writes w x y)
    {f : Tape → Tape} (hf : Poly f) (P : Polynomial ℕ)
    (hb : ∀ i j, j ≤ k i → (f^[j] (y i)).length ≤ P.eval (w i)) :
    Writes w x (fun i => f^[k i] (y i)) := by
  obtain ⟨Q,hQ⟩ := hk.output_bound
  have hc := hk.then_apply (Poly.const [.comma])
  have hp := hk.append (hc.append hy)
  obtain ⟨M,T,hM,ht⟩ := hf
  let N := EffectiveLibraryOutput.printer []
  have hn : ∀ i, Finite (N.tm.Γ i) := fun _ => inferInstanceAs (Finite Γ')
  apply hp.trans
  let R := Q+1+(Q*(T.comp P+4*P+5)+1)
  refine ⟨repeater M N,R + (Q + 1 + P),finite M N hM hn,?_⟩
  intro i
  have h₁ := hQ i
  rw [unary_length] at h₁
  have h₂ : (y i).length ≤ P.eval (w i) := hb i 0 (Nat.zero_le _)
  rw [eval_add]
  constructor
  · refine le_trans ?_ (Nat.le_add_left _ _)
    simp only [List.length_append,List.length_singleton,unary_length,eval_add,eval_one]
    omega
  · refine extend_time (evaluate M N (k i) f (y i) (P.eval (w i))
        (T.eval (P.eval (w i))) ?_ (hb i)) (le_trans ?_ (Nat.le_add_right _ _))
    · intro j hj
      rw [Function.iterate_succ_apply']
      exact extend_time (ht _).2 (poly_mono T (hb i j hj.le))
    · simp only [R,eval_add,eval_one,eval_mul,eval_comp,eval_ofNat]
      exact Nat.add_le_add (Nat.add_le_add_right h₁ _) (Nat.add_le_add_right (Nat.mul_le_mul_right _ h₁) _)

end FourierSchur.EffectiveLibraryLoop

end

/-! # Arithmetic for polynomially bounded counters

The runtime measure is explicit. Conversion to unary, addition, and
multiplication below are intended for loop bounds and precision registers
of polynomially bounded value. Encoding the input and output in binary
does not convert this into a bit-complexity bound for large values.
-/

set_option autoImplicit false
set_option maxHeartbeats 160000
noncomputable section
namespace FourierSchur.EffectiveLibraryArithmetic
open Computability Model.Generation EffectiveLibraryFrame EffectiveLibraryTime
open EffectiveLibraryScan EffectiveLibraryLoop
open EffectiveLibraryOutput (poly_mono extend_time)
open Polynomial

variable {ι : Type} {w : ι → ℕ} {x y : ι → Tape} {m n : ι → ℕ}

def cut (after : Bool) : Reader Bool where
  initial := false
  next b s := b || decide (s = Γ'.comma)
  emit b s := if b = after ∧ s ≠ Γ'.comma then [s] else []
  finish _ := []

theorem cut_data (after b : Bool) (n : ℕ) :
    scan (cut after) b (unary n) = if b = after then unary n else [] := by
  induction n with
  | zero => simp [unary,scan,cut]
  | succ n ih =>
    rw [unary_succ,scan]
    cases b <;> cases after <;> simp_all [cut]

theorem cut_pair (after : Bool) (m n : ℕ) :
    read (cut after) (unary m ++ .comma :: unary n) =
      if after then unary n else unary m := by
  change scan (cut after) false _ = _
  induction m with
  | zero =>
    change scan (cut after) false (.comma :: unary n) = _
    rw [scan]
    have he : (cut after).emit false .comma = [] := by simp [cut]
    rw [he,List.nil_append,show (cut after).next false .comma = true from rfl,cut_data]
    cases after <;> simp [unary]
  | succ m ih =>
    rw [unary_succ,List.cons_append,scan,show (cut after).next false (.bit false) = false from rfl,ih]
    cases after <;> rfl

def accumulate (t : Tape) : Tape := t ++ read (cut false) t

theorem poly_accumulate : Poly accumulate := by
  exact poly_id.append (poly_read _)

theorem accumulation (m n : ℕ) :
    accumulate^[n] (unary m ++ [.comma]) = unary m ++ .comma :: unary (n*m) := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,accumulate,cut_pair,Nat.succ_mul,unary_add,
      List.append_assoc,List.cons_append]
    rfl

theorem add (hm : Writes w x (fun i => unary (m i)))
    (hn : Writes w x (fun i => unary (n i))) :
    Writes w x (fun i => unary (m i + n i)) := by
  simp only [unary_add]
  exact hm.append hn

theorem mul (hm : Writes w x (fun i => unary (m i)))
    (hn : Writes w x (fun i => unary (n i))) :
    Writes w x (fun i => unary (m i * n i)) := by
  obtain ⟨P,hp⟩ := hm.output_bound
  obtain ⟨Q,hq⟩ := hn.output_bound
  have hs := hn.append (hn.then_apply (Poly.const [.comma]))
  have hb : ∀ i j, j ≤ m i →
      (accumulate^[j] (unary (n i) ++ [.comma])).length ≤ (Q+1+P*Q).eval (w i) := by
    intro i j hj
    have h₁ := hp i
    have h₂ := hq i
    rw [unary_length] at h₁ h₂
    rw [accumulation,List.length_append,List.length_cons,unary_length,unary_length,
      eval_add,eval_add,eval_one,eval_mul]
    have := Nat.mul_le_mul (hj.trans h₁) h₂
    omega
  have h := (bounded_iterate hm hs poly_accumulate _ hb).then_apply (poly_read (cut true))
  simp only [accumulation,cut_pair,ite_true] at h
  exact h

/-- Ordinary binary increment with a one-bit carry. -/
def increment : Reader Bool where
  initial := true
  next c x := match x with
    | .bit b => c && b
    | _ => false
  emit c x := match x with
    | .bit b => [.bit (b ^^ c)]
    | _ => [x]
  finish b := if b then [.bit true] else []

theorem pass (s : List Bool) :
    scan increment false (s.map Γ'.bit) = s.map Γ'.bit := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    cases b <;> exact congrArg (List.cons _) ih

theorem positive_increment (u : PosNum) :
    scan increment true ((encodePosNum u).map Γ'.bit) = (encodePosNum u.succ).map Γ'.bit := by
  induction u with
  | one => rfl
  | bit0 u ih => exact congrArg (List.cons (Γ'.bit true)) (pass _)
  | bit1 u ih => exact congrArg (List.cons (Γ'.bit false)) ih

def binary (n : ℕ) := (encodeNat n).map Γ'.bit

theorem binary_increment (n : ℕ) : read increment (binary n) = binary (n+1) := by
  have hs : ((n+1:ℕ) : Num) = (n:Num).succ := by
    apply Num.toNat_injective
    rw [Num.succ_to_nat,Num.to_of_nat,Num.to_of_nat]
  unfold binary encodeNat
  rw [hs]
  cases (n : Num) with
  | zero => rfl
  | pos u => exact positive_increment u

theorem count_binary (n : ℕ) : (read increment)^[n] [] = binary n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,binary_increment]

theorem encode (hn : Writes w x (fun i => unary (n i))) :
    Writes w x (fun i => unsigned (n i)) := by
  obtain ⟨P,hp⟩ := hn.output_bound
  have hb : ∀ i j, j ≤ n i → ((read increment)^[j] []).length ≤ P.eval (w i) := by
    intro i j h
    have ht := hp i
    rw [unary_length] at ht
    rw [count_binary,binary,List.length_map]
    exact (FlipTM.value_nat _).2.trans (h.trans ht)
  have h := bounded_iterate hn (hn.then_apply (Poly.const [])) (poly_read increment) P hb
  simp only [count_binary] at h
  exact h.append (hn.then_apply (Poly.const [.comma]))

def peel : Reader Bool where
  initial := false
  next _ _ := true
  emit b a := if b then [a] else []
  finish _ := []

theorem peel_tail (x : Tape) : read peel x = x.tail := by
  have h (y : Tape) : scan peel true y = y := by
    induction y with
    | nil => rfl
    | cons a y ih => exact congrArg (List.cons a) ih
  cases x with
  | nil => rfl
  | cons a y => exact h y

theorem poly_drop (n : ℕ) : Poly (fun x => x.drop n) := by
  induction n with
  | zero => simp only [List.drop_zero]; exact poly_id
  | succ n ih =>
    have he : (fun x : Tape => x.drop (n+1)) = read peel ∘ (fun x => x.drop n) := by
      funext x
      have hd (v : Tape) : v.tail = v.drop 1 := by cases v <;> rfl
      rw [Function.comp_apply,peel_tail,hd,List.drop_drop]
    rw [he]
    exact Poly.comp (poly_read _) ih

def leading : Reader Bool where
  initial := true
  next b x := b && decide (x = Γ'.bit false)
  emit b x := if b ∧ x = Γ'.bit false then [x] else []
  finish _ := []

theorem first_run (n : ℕ) (x : Tape) :
    read leading (unary n ++ Γ'.bit true :: x) = unary n := by
  have h (y : Tape) : scan leading false y = [] := by
    induction y with
    | nil => rfl
    | cons a y ih => exact ih
  induction n with
  | zero => exact h _
  | succ n ih =>
    rw [unary_succ,List.cons_append]
    exact congrArg (List.cons _) ih

theorem extract_count (n : ℕ) :
    read leading ((unsigned 1 ++ Flip.description n).drop FlipTM.pre.length) = unary n := by
  rw [FlipTM.description_layout]
  simp only [List.append_assoc,List.drop_left]
  exact first_run n _

/-- Reuse the actual precision counter of the one-gate generator. -/
theorem decode (h : Writes w x (fun i => unsigned (n i))) (P : Polynomial ℕ)
    (hb : ∀ i, n i ≤ P.eval (w i)) : Writes w x (fun i => unary (n i)) := by
  let f i := unsigned 1 ++ Flip.description (n i)
  have hw : Writes w (fun i => EffectiveLibraryOutput.request (n i)) f := by
    refine ⟨FlipTM.aux,(P+2) + FlipTM.time.comp (1+P),fun _ => inferInstanceAs (Finite Γ'),?_⟩
    intro i
    simp only [eval_add,eval_comp,eval_one,eval_ofNat]
    constructor
    · exact (EffectiveLibraryOutput.request_length _).trans
        ((Nat.add_le_add_right (hb i) _).trans (Nat.le_add_right _ _))
    · have ho : Prints FlipTM.aux (EffectiveLibraryOutput.request (n i)) (f i)
          (FlipTM.time.eval (1+n i)) := by
        change Nonempty (Turing.TM2OutputsInTime FlipTM.machine
          ((EffectiveLibraryOutput.request (n i)).map id) (some ((f i).map id)) _)
        rw [List.map_id,List.map_id]
        exact FlipTM.outputs [] _
      exact extend_time ho ((poly_mono FlipTM.time (Nat.add_le_add_left (hb i) _)).trans
        (Nat.le_add_left _ _))
  have hx := ((h.then_apply (Poly.const [Γ'.comma])).append h).trans hw
  have H := (hx.then_apply (poly_drop FlipTM.pre.length)).then_apply (poly_read leading)
  simp only [f,extract_count] at H
  exact H

theorem binary_add (hm : Writes w x (fun i => unsigned (m i)))
    (hn : Writes w x (fun i => unsigned (n i))) (P Q : Polynomial ℕ)
    (hp : ∀ i, m i ≤ P.eval (w i)) (hq : ∀ i, n i ≤ Q.eval (w i)) :
    Writes w x (fun i => unsigned (m i + n i)) := by
  exact encode (add (decode hm P hp) (decode hn Q hq))

theorem binary_mul (hm : Writes w x (fun i => unsigned (m i)))
    (hn : Writes w x (fun i => unsigned (n i))) (P Q : Polynomial ℕ)
    (hp : ∀ i, m i ≤ P.eval (w i)) (hq : ∀ i, n i ≤ Q.eval (w i)) :
    Writes w x (fun i => unsigned (m i * n i)) := by
  exact encode (mul (decode hm P hp) (decode hn Q hq))

end FourierSchur.EffectiveLibraryArithmetic

end

/-! # Signed integer operations for counters of polynomial magnitude -/

noncomputable section
namespace FourierSchur.EffectiveLibrarySigned
open Computability Model.Generation EffectiveLibraryTime EffectiveLibraryScan
open EffectiveLibraryArithmetic EffectiveLibraryLoop

variable {ι : Type} {w : ι → ℕ} {x : ι → Tape} {m n : ι → ℕ} {u v : ι → ℤ}

theorem repeated_tail (m n : ℕ) :
    (read peel)^[n] (unary m) = unary (m-n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,peel_tail,← Nat.sub_sub]
    cases m-n with
    | zero => rfl
    | succ k => rw [unary_succ]; rfl

theorem sub (hm : Writes w x (fun i => unary (m i))) (hn : Writes w x (fun i => unary (n i))) :
    Writes w x (fun i => unary (m i - n i)) := by
  obtain ⟨P,hp⟩ := hm.output_bound
  have hb : ∀ i j, j ≤ n i → ((read peel)^[j] (unary (m i))).length ≤ P.eval (w i) := by
    intro i j _
    have h := hp i
    rw [unary_length] at h
    rw [repeated_tail,unary_length]
    exact (Nat.sub_le _ _).trans h
  simpa only [repeated_tail] using bounded_iterate hn hm (poly_read peel) P hb

/-- Difference of two nonnegative counters. -/
def Rep (w : ι → ℕ) (x : ι → Tape) (f : ι → ℤ) : Prop :=
  ∃ a b : ι → ℕ, Writes w x (fun i => unary (a i)) ∧ Writes w x (fun i => unary (b i)) ∧
    ∀ i, f i = (a i : ℤ) - b i

theorem Rep.add (hu : Rep w x u) (hv : Rep w x v) : Rep w x (fun i => u i + v i) := by
  obtain ⟨a,b,ha,hb,h₁⟩ := hu
  obtain ⟨c,d,hc,hd,h₂⟩ := hv
  refine ⟨fun i => a i+c i,fun i => b i+d i,EffectiveLibraryArithmetic.add ha hc,
    EffectiveLibraryArithmetic.add hb hd,?_⟩
  intro i
  simp only [h₁,h₂]; push_cast; ring

theorem Rep.neg (hu : Rep w x u) : Rep w x (fun i => -u i) := by
  obtain ⟨a,b,ha,hb,h⟩ := hu
  exact ⟨b,a,hb,ha,by intro i; simp only [h,neg_sub]⟩

theorem Rep.mul (hu : Rep w x u) (hv : Rep w x v) : Rep w x (fun i => u i * v i) := by
  obtain ⟨a,b,ha,hb,h₁⟩ := hu
  obtain ⟨c,d,hc,hd,h₂⟩ := hv
  refine ⟨fun i => a i*c i+b i*d i,fun i => a i*d i+b i*c i,
    EffectiveLibraryArithmetic.add (EffectiveLibraryArithmetic.mul ha hc)
      (EffectiveLibraryArithmetic.mul hb hd),
    EffectiveLibraryArithmetic.add (EffectiveLibraryArithmetic.mul ha hd)
      (EffectiveLibraryArithmetic.mul hb hc),?_⟩
  intro i
  simp only [h₁,h₂]; push_cast; ring

def signReader (b : Bool) : Reader (Option Bool) where
  initial := none
  next s a := some (s.getD (decide (a = Γ'.bit b)))
  emit s a := match s with
    | none => []
    | some true => [a]
    | some false => if a = .comma then [.comma] else []
  finish _ := []

theorem sign_bits (b t : Bool) (xs : List Bool) :
    scan (signReader b) (some t) (xs.map Γ'.bit ++ [.comma]) =
      if t then xs.map Γ'.bit ++ [.comma] else [.comma] := by
  induction xs with
  | nil => cases t <;> rfl
  | cons a xs ih =>
    rw [List.map_cons,List.cons_append,scan,
      show (signReader b).next (some t) (.bit a) = some t from rfl,ih]
    cases t <;> rfl

def part (b : Bool) (u : ℤ) : ℕ := if decide (u < 0) = b then u.natAbs else 0

theorem sign_read (b : Bool) (u : ℤ) :
    read (signReader b) (signed u) = unsigned (part b u) := by
  change scan (signReader b) (some (decide (Γ'.bit (decide (u < 0)) = Γ'.bit b)))
    ((encodeNat u.natAbs).map Γ'.bit ++ [.comma]) = _
  rw [sign_bits]
  by_cases h : decide (u < 0) = b
  · simp [h,part,unsigned]
  · rw [if_neg (by simpa using h),part,if_neg h]
    rfl

theorem bounded_rep (hu : Writes w x (fun i => signed (u i))) (P : Polynomial ℕ)
    (h : ∀ i, (u i).natAbs ≤ P.eval (w i)) : Rep w x u := by
  have parts (b : Bool) : Writes w x (fun i => unary (part b (u i))) := by
    have h₁ := hu.then_apply (poly_read (signReader b))
    simp only [sign_read] at h₁
    refine decode h₁ P ?_
    intro i
    unfold part
    split_ifs
    · exact h i
    · exact Nat.zero_le _
  refine ⟨fun i => part false (u i),fun i => part true (u i),parts _,parts _,?_⟩
  intro i
  unfold part
  by_cases h' : u i < 0
  · simp [h',abs_of_neg h']
  · simp [h',abs_of_nonneg (not_lt.mp h')]

def nonemptyReader : Reader Bool where
  initial := false
  next _ _ := true
  emit _ _ := []
  finish b := [.bit b]

theorem sign_write (m : ℕ) : read nonemptyReader (unary m) = [.bit (decide (0 < m))] := by
  have h (x : Tape) : scan nonemptyReader true x = [.bit true] := by
    induction x with
    | nil => rfl
    | cons a x ih => exact ih
  cases m with
  | zero => rfl
  | succ m =>
    rw [unary_succ,decide_eq_true (Nat.succ_pos _)]
    exact h _

theorem Rep.signed_output (hu : Rep w x u) : Writes w x (fun i => signed (u i)) := by
  obtain ⟨a,b,ha,hb,h⟩ := hu
  have hn := sub hb ha
  have hs := hn.then_apply (poly_read nonemptyReader)
  have hm := encode (EffectiveLibraryArithmetic.add (sub ha hb) hn)
  have he : (fun i => signed (u i)) = (fun i =>
      read nonemptyReader (unary (b i - a i)) ++ unsigned ((a i-b i)+(b i-a i))) := by
    funext i
    rw [sign_write,signed,unsigned,show (u i).natAbs = (a i-b i)+(b i-a i) by have := h i; omega]
    simp only [List.singleton_append]
    have hz : u i < 0 ↔ 0 < b i-a i := by have := h i; omega
    simp only [hz]
  rw [he]
  exact hs.append hm

theorem signed_add (hu : Writes w x (fun i => signed (u i)))
    (hv : Writes w x (fun i => signed (v i))) (P Q : Polynomial ℕ)
    (hp : ∀ i, (u i).natAbs ≤ P.eval (w i)) (hq : ∀ i, (v i).natAbs ≤ Q.eval (w i)) :
    Writes w x (fun i => signed (u i + v i)) := by
  exact ((bounded_rep hu P hp).add (bounded_rep hv Q hq)).signed_output

theorem signed_mul (hu : Writes w x (fun i => signed (u i)))
    (hv : Writes w x (fun i => signed (v i))) (P Q : Polynomial ℕ)
    (hp : ∀ i, (u i).natAbs ≤ P.eval (w i)) (hq : ∀ i, (v i).natAbs ≤ Q.eval (w i)) :
    Writes w x (fun i => signed (u i * v i)) := by
  exact ((bounded_rep hu P hp).mul (bounded_rep hv Q hq)).signed_output

end FourierSchur.EffectiveLibrarySigned

end

/-! # Unconditional single-request synthesis over the effective library -/
noncomputable section
namespace FourierSchur.EffectiveLibrarySynthesis
open Model Library EffectiveLibrary EffectiveLibraryOutput

variable {G : Alphabet}

theorem per_request (hG : Good G) :
    ∃ c : ℕ, ∀ (n r : ℕ) (C : Circuit n),
      ∃ D : Circuit (n+1), Witness G c 11 r C D ∧ Fixed D := by
  obtain ⟨c,hc⟩ := SolovayKitaev.finite_synthesis hG.2.1 hG.2.2.1
  refine ⟨c,?_⟩
  intro n r C
  obtain ⟨D,hD⟩ := hc n r C
  exact ⟨D,hD,every_word hG.2.2.2 D hD.1⟩

theorem arbitrary_error (hG : Good G) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (C : Circuit n) (ε : ℝ), 0 < ε → ε < 1/2 →
      ∃ D : Circuit (n+1), Allowed G D ∧ Fixed D ∧ C.length ≤ D.length ∧
        (D.length:ℝ) ≤ K * C.length * Real.log ((C.length:ℝ) / ε)^11 ∧
        Implements D (clean n 1) ((clean n 1).comp (run C).toLinearIsometry) ε := by
  obtain ⟨K,hK,h⟩ := SynthesisCost.arbitrary_error hG.2.1 hG.2.2.1
  refine ⟨K,hK,?_⟩
  intro n C ε he hf
  obtain ⟨D,hD,h'⟩ := h n C ε he hf
  exact ⟨D,hD,every_word hG.2.2.2 D hD,h'⟩

end FourierSchur.EffectiveLibrarySynthesis

end

/-! # Generation of padded families with an unchanged gate list -/

noncomputable section
namespace FourierSchur.EffectiveLibraryWidth
open Model Model.Generation Control Computability Library EffectiveLibrary
open EffectiveLibraryScan EffectiveLibraryTime EffectiveLibraryArithmetic

def grow : Reader Bool :=
  { increment with
    emit := fun c x => match x with
      | .comma => (if c then [Γ'.bit true] else []) ++ [.comma]
      | _ => increment.emit c x
    finish := fun _ => [] }

theorem unchanged (t : Tape) : scan grow false t = t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | bit b => cases b <;> exact congrArg (List.cons _) ih
    | _ => exact congrArg (List.cons _) ih

theorem scan_bits (xs : List Bool) (c : Bool) (t : Tape) :
    scan grow c (xs.map Γ'.bit ++ Γ'.comma :: t) =
      scan increment c (xs.map Γ'.bit) ++ Γ'.comma :: t := by
  induction xs generalizing c with
  | nil =>
    change ((if c then [Γ'.bit true] else []) ++ [Γ'.comma]) ++ scan grow false t =
      (if c then [Γ'.bit true] else []) ++ Γ'.comma :: t
    rw [List.append_assoc,List.singleton_append,unchanged]
  | cons a xs ih =>
    rw [List.map_cons,List.cons_append,scan,scan,ih,List.append_assoc] <;> rfl

theorem grow_header (n : ℕ) (t : Tape) :
    read grow (unsigned n ++ t) = unsigned (n+1) ++ t := by
  simp only [unsigned,List.append_assoc,List.singleton_append]
  change scan grow true _ = _
  rw [scan_bits]
  exact congrArg (fun z => z ++ Γ'.comma :: t) (binary_increment n)

theorem preserves_description {n p : ℕ} {g : Gate n} {s : Tape} (h : Describes p g s) :
    Describes p (placeGate (flat n 1) g) s := by
  obtain ⟨A,hA,rfl⟩ := h
  exact ⟨A,hA,rfl⟩

theorem preserves_list {n p : ℕ} {C : Circuit n} {ts : List Tape}
    (hs : List.Forall₂ (Describes p) C ts) :
    List.Forall₂ (Describes p) (place (flat n 1) C) ts := by
  induction hs with
  | nil => exact .nil
  | cons h _ ih => exact .cons (preserves_description h) ih

theorem uniform_flag {ι : Type} {params : Encoding ι Bool} {width : ι → ℕ}
    {C : ∀ i, Circuit (width i)} (h : Generation.Uniform params width C) :
    Generation.Uniform params (fun i => width i + 1)
      (fun i => place (flat (width i) 1) (C i)) := by
  obtain ⟨y,hw,hy⟩ := (uniform_iff _ _).mp h
  apply (uniform_iff _ _).mpr
  refine ⟨fun t => read grow (y t),?_,?_⟩
  · have hc : charge params (width := fun i => width i + 1)
        (fun i => place (flat (width i) 1) (C i)) = charge params C := by
      funext t; simp [charge,place_length]
    rw [hc]
    exact hw.then_apply (poly_read _)
  · intro t
    obtain ⟨ts,hs,he⟩ := hy t
    refine ⟨ts,preserves_list hs,?_⟩
    simp only [he,grow_header]

/-- For a target family already over the library, a single polynomial-time
machine handles all instances, accuracy requests, and matrix precisions.
It adds an idle flag, even if the width itself has a long encoding. -/
theorem uniform_allowed {G : Alphabet} {ι : Type} {params : Encoding ι Bool} {width : ι → ℕ}
    {C : ∀ i, Circuit (width i)} (h : Generation.Uniform params width C)
    (ha : ∀ i, Allowed G (C i)) :
    ∃ D : ∀ t : ι × ℕ, Circuit (width t.1 + 1),
      Generation.Uniform (requests params) (fun t => width t.1 + 1) D ∧
      ∀ t, Witness G 1 0 t.2 (C t.1) (D t) := by
  refine ⟨fun t => place (flat (width t.1) 1) (C t.1),
    EffectiveLibraryInput.requests_uniform (uniform_flag h),?_⟩
  intro t
  change Witness G 1 0 t.2 (C t.1) (place (flat (width t.1) 1) (C t.1))
  refine ⟨LibrarySynthesis.allowed_place _ (ha t.1),?_,?_,?_⟩
  · exact (place_length _ _).symm.le
  · simp [place_length]
  · intro x _
    rw [run_place]
    change ‖extend finSumFinEquiv (run (C t.1)) (clean (width t.1) 1 x) -
      clean (width t.1) 1 (run (C t.1) x)‖ ≤ _
    rw [extend_clean,sub_self,norm_zero]
    positivity

end FourierSchur.EffectiveLibraryWidth

end
end

-- SK Access
section

/-! # Obtaining the library's integer input from the efficient gate hypothesis -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKAccess
open Model Generation EffectiveLibrary EffectiveLibraryOutput EffectiveLibraryFrame Library
variable {G : Alphabet}

def Printed {k : ℕ} (hk : k=1 ∨ k=2) (U : UnitaryOn k)
    (Y : ℕ → Numerators k) : Prop :=
  ∃ (M : Machine) (P : Polynomial ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
    ∀ p, Prints M (request p) (unsigned k ++ record (canonical hk U) (Y p))
      (P.eval (1+p))

theorem one_gate (he : Efficient G) {k : ℕ} (hk : k=1 ∨ k=2) (U : UnitaryOn k)
    (hU : U ∈ G k) :
    ∃ Y : ℕ → Numerators k, (∀ p, Accurate U (Y p) p) ∧ Printed hk U Y := by
  obtain ⟨M,P,hf,h⟩ := (fixed_iff _).mp (he k hk U hU)
  have h' (p : ℕ) : ∃ A : Numerators k, Accurate U A p ∧
      Prints M (request p) (unsigned k ++ record (canonical hk U) A) (P.eval (1+p)) := by
    obtain ⟨ts,ht,hp⟩ := h p
    cases ht with
    | cons hg hs =>
      cases hs
      obtain ⟨A,hA,rfl⟩ := hg
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hp
      exact ⟨A,hA,hp⟩
  choose Y hY using h'
  exact ⟨Y,fun p => (hY p).1,M,P,hf,fun p => (hY p).2⟩

theorem library (h : Good G) :
    ∃ Y : ∀ k, UnitaryOn k → ℕ → Numerators k, ∀ k, ∀ U ∈ G k,
      (∀ p, Accurate U (Y k U p) p) ∧ (∀ hk, Printed hk U (Y k U)) := by
  classical
  have hex (k : ℕ) (U : UnitaryOn k) : ∃ Z : ℕ → Numerators k, U ∈ G k →
      (∀ p, Accurate U (Z p) p) ∧ (∀ hk, Printed hk U Z) := by
    by_cases hu : U ∈ G k
    · have hk : k=1 ∨ k=2 := by
        by_contra! he
        rw [h.1 k he.1 he.2] at hu
        simp at hu
      obtain ⟨Z,hz,hp⟩ := one_gate h.2.2.2 hk U hu
      exact ⟨Z,fun _ => ⟨hz,fun _ => hp⟩⟩
    · exact ⟨fun _ _ _ => (0,0),fun hx => False.elim (hu hx)⟩
  choose Y hY using hex
  exact ⟨Y,hY⟩

theorem fixed (h : Good G) :
    ∃ c : ℕ, ∀ (n r : ℕ) (C : Circuit n),
      ∃ D : Circuit (n+1), Fixed D ∧ Witness G c 11 r C D := by
  obtain ⟨c,hc⟩ := SolovayKitaev.finite_synthesis h.2.1 h.2.2.1
  refine ⟨c,fun n r C => ?_⟩
  obtain ⟨D,hd⟩ := hc n r C
  exact ⟨D,every_word h.2.2.2 D hd.1,hd⟩

end FourierSchur.SKAccess

end
end

-- Phase Log Inverse
section

/-!
# Forward and inverse phase correction with per-call errors

The reverse schedule uses the same retained parameters and toggles
inversion. Local estimates are only needed on the ideal forward input
of each call. The physical space can include arbitrary clean workspace.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.PhaseLogInverse
open PhaseLogCalls PhaseLogRetained PhaseLogResult PhaseLogHecke PhaseLogComplete
open HeckeEncoding Matrix Set

def flip (q : Query) : Query := ⟨q.parameter,q.conjugate,!q.inverse⟩

def backwards (l : List Query) : List Query := l.reverse.map flip

theorem reverse_length (l : List Query) : (backwards l).length = l.length := by
  simp [backwards]

theorem reverse_inside {h : ℝ} {l : List Query} (hl : Inside h l) :
    Inside h (backwards l) := by
  intro q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  exact hl r (List.mem_reverse.mp hr)

theorem reverse_retained (h : ℝ) (n p : ℕ) :
    backwards (program n p h) = (backwards (program n p (-1))).map (scale (-h)) := by
  have hr : program n p h = (program n p (-1)).map (scale (-h)) := (retained _ _ _).symm
  rw [hr,backwards,backwards,← List.map_reverse,List.map_map,List.map_map]
  rfl

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
theorem gate_flip (S : ℝ → Matrix ι ι ℂ) (q : Query) :
    gate S (flip q) = (gate S q)ᴴ := by
  cases q with
  | mk a c b => cases b <;> simp [flip,gate]

theorem run_reverse (S : ℝ → Matrix ι ι ℂ) (l : List Query) :
    run S (backwards l) = (run S l)ᴴ := by
  induction l with
  | nil => simp [backwards,run]
  | cons q l ih =>
    rw [show backwards (q::l) = backwards l ++ [flip q] by simp [backwards],
      run_append,ih,run,run,one_mul,gate_flip,run,Matrix.conjTranspose_mul]

omit [DecidableEq κ] in
theorem norm_embed (J : Matrix κ ι ℂ) (hj : Jᴴ * J = 1) (X : Matrix ι α ℂ) :
    ‖J * X‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq,sq,← Matrix.l2_opNorm_conjTranspose_mul_self,← Matrix.l2_opNorm_conjTranspose_mul_self,
    Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Jᴴ,hj,Matrix.one_mul]

theorem reverse_error (H : Matrix κ κ ℂ) (hu : Hᴴ * H = 1) (X Y : Matrix κ α ℂ) :
    ‖Hᴴ * Y - X‖ = ‖H * X - Y‖ := by
  have hv := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hu
  rw [← norm_embed H hu,Matrix.mul_sub,← Matrix.mul_assoc,hv,Matrix.one_mul,norm_sub_rev]

theorem clm_reverse (H : Matrix κ κ ℂ) (hu : Hᴴ * H = 1) (X Y : Matrix κ α ℂ) :
    ‖(Matrix.toEuclideanLin (Hᴴ * Y - X)).toContinuousLinearMap‖ =
      ‖(Matrix.toEuclideanLin (H * X - Y)).toContinuousLinearMap‖ := by
  exact reverse_error H hu X Y

theorem inverse {k d : ℕ} {T : HeckeTensor.Realization k d}
    {S : ℂ → Matrix (Register k d) (Register k d) ℂ} {n p : ℕ} {h ε : ℝ}
    (hε : 0 ≤ ε) (hu : (applied S n p h)ᴴ * applied S n p h = 1)
    (he : Accurate T (applied S n p h) h ε) :
    ‖(Matrix.toEuclideanLin (run (fun a : ℝ => S a) (backwards (program n p h)) *
      atParameter T h - atParameter T 0)).toContinuousLinearMap‖ ≤ ε := by
  rw [run_reverse]
  apply (clm_reverse _ hu _ _).trans_le
  exact PhaseLogCoherent.op_error hε he

def circuit (V : Query → Matrix κ κ ℂ) : List Query → Matrix κ κ ℂ
  | [] => 1
  | q::l => circuit V l * V q

/-- X is the current ideal trajectory on the allowed input space.
    J embeds it into the physical machine with clean workspace. -/
def Local (S : ℝ → Matrix ι ι ℂ) (J : Matrix κ ι ℂ) (V : Query → Matrix κ κ ℂ)
    (δ : ℝ) : List Query → Matrix ι α ℂ → Prop
  | [], _ => True
  | q::l, X => (V q)ᴴ * V q = 1 ∧ ‖V q * (J * X) - J * (gate S q * X)‖ ≤ δ ∧
      Local S J V δ l (gate S q * X)

variable {S : ℝ → Matrix ι ι ℂ} {J : Matrix κ ι ℂ} {V : Query → Matrix κ κ ℂ}
  {δ ε : ℝ} {l : List Query} {X Y : Matrix ι α ℂ}

theorem telescope (hl : Local S J V δ l X) :
    (circuit V l)ᴴ * circuit V l = 1 ∧
    ‖circuit V l * (J * X) - J * (run S l * X)‖ ≤ l.length * δ := by
  induction l generalizing X with
  | nil => simp [circuit,run]
  | cons q l ih =>
    obtain ⟨hv,he,hr⟩ := hl
    obtain ⟨hu,hh⟩ := ih hr
    refine ⟨?_,?_⟩
    · rw [circuit,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (circuit V l)ᴴ,
        hu,Matrix.one_mul,hv]
    · rw [circuit,run,Matrix.mul_assoc,Matrix.mul_assoc (run S l)]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (circuit V l * (J * (gate S q * X))) _).trans ?_
      rw [← Matrix.mul_sub,norm_embed _ hu,List.length_cons,Nat.cast_add,Nat.cast_one,
        add_mul,one_mul,add_comm _ δ]
      exact add_le_add he hh

theorem both_directions (hj : Jᴴ * J = 1) (hl : Local S J V δ l X)
    (he : ‖run S l * X - Y‖ ≤ ε) :
    ‖circuit V l * (J * X) - J * Y‖ ≤ l.length * δ + ε ∧
    ‖(circuit V l)ᴴ * (J * Y) - J * X‖ ≤ l.length * δ + ε := by
  obtain ⟨hu,hh⟩ := telescope hl
  rw [reverse_error _ hu,and_self]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (J * (run S l * X)) _).trans ?_
  rw [← Matrix.mul_sub,norm_embed J hj]
  exact add_le_add hh he

end FourierSchur.PhaseLogInverse

end
end

-- Phase Log Prefix
section

/-!
# Prefix selection in the transported paired-word basis

The classical sectors are indexed just by their total content. The
preservation assumption concerns physical generators on the two words.
There is no assumption on individual basis vectors or on their phases.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.PhaseLogPrefix
open HeckeEncoding HeckeTensor PhaseLogHecke PhaseLogImage PhaseLogRigidity PhaseLogJucys
open Matrix

variable {k d : ℕ} {T : Realization k d} {t : ℝ} {b : Bool} {n : ℕ}

theorem sandwich (ht : 0 < t) (T : Realization k d) (b : Bool) (i : Fin k)
    (R : Matrix (Register k d) (Register k d) ℂ) (hc : Commute R (J T b i t)) :
    Commute ((W T t (principal t d))ᴴ * R * W T t (principal t d))
      (diagonal (PhaseLogJucys.scalar (d:=d) t b i)) := by
  let E := W T t (principal t d)
  let D := diagonal (PhaseLogJucys.scalar (d:=d) t b i)
  have he : J T b i t * E = E * D := intertwine T ht b i
  have hd : Dᴴ = D := by simp [D,PhaseLogJucys.scalar,Matrix.diagonal_conjTranspose]
  have hh : Eᴴ * J T b i t = D * Eᴴ := by
    have h := congrArg Matrix.conjTranspose he
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,J_star T b i ht,hd] at h
    exact h
  change (Eᴴ * R * E) * D = D * (Eᴴ * R * E)
  rw [Matrix.mul_assoc,← he,← Matrix.mul_assoc,Matrix.mul_assoc Eᴴ,hc.eq,
    ← Matrix.mul_assoc Eᴴ,hh]
  simp only [Matrix.mul_assoc]

theorem entry_equal {B : Matrix (Labels k d) (Labels k d) ℂ} (ht : 0 < t)
    (hc : ∀ i : Fin k, i.val < n → Commute B (diagonal (PhaseLogJucys.scalar (d:=d) t b i)))
    {x y : Labels k d} (h : B x y ≠ 0) : statistic b n x = statistic b n y := by
  unfold statistic
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < n
  · rw [if_pos hi,if_pos hi]
    have he := congrArg (fun M => M x y) (hc i hi).eq
    change (B * diagonal (PhaseLogJucys.scalar (d:=d) t b i)) x y = (diagonal (PhaseLogJucys.scalar (d:=d) t b i) * B) x y at he
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm _ (B x y)] at he
    exact HeckeUnits.eigen_injective ht (Complex.ofReal_injective (mul_left_cancel₀ h he.symm))
  · simp [hi]

theorem commutes_projector (ht : 0 < t) (T : Realization k d)
    (R : Matrix (Register k d) (Register k d) ℂ)
    (hc : ∀ u : ℕ, u+1 < n → Commute R (side b (family t k d u))) (c : ℤ) :
    Commute (proj k d b n c) ((W T t (principal t d))ᴴ * R * W T t (principal t d)) := by
  let B := (W T t (principal t d))ᴴ * R * W T t (principal t d)
  have hd (i : Fin k) (hi : i.val < n) : Commute B (diagonal (PhaseLogJucys.scalar (d:=d) t b i)) :=
    sandwich ht T b i R (J_commute T ht b n R hc i hi)
  change diagonal (indicator b n c) * B = B * diagonal (indicator b n c)
  ext x y
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases h : B x y = 0
  · simp [h]
  · rw [indicator,indicator,entry_equal ht hd h,mul_comm]

def PreservesPrefix (T : Realization k d) (t : ℝ)
    (S : Matrix (Register k d) (Register k d) ℂ) : Prop :=
  ∀ b n c, ∀ u : ℕ, u+1 < n →
    Commute (atParameter T 0 * proj k d b n c * (atParameter T 0)ᴴ)
      (Sᴴ * side b (family t k d u) * S)

theorem pushforward {ι : Type*} [Fintype ι] [DecidableEq ι] {R S G : Matrix ι ι ℂ}
    (hu : Sᴴ * S = 1) (hc : Commute R (Sᴴ * G * S)) : Commute (S * R * Sᴴ) G := by
  have hh := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hu
  have he := congrArg (fun M => S * M * Sᴴ) hc.eq
  change S * (R * (Sᴴ * G * S)) * Sᴴ = S * (Sᴴ * G * S * R) * Sᴴ at he
  rw [← Matrix.mul_assoc S (Sᴴ * G * S),← Matrix.mul_assoc S (Sᴴ * G),
    ← Matrix.mul_assoc S Sᴴ,hh,Matrix.one_mul] at he
  simp only [Matrix.mul_assoc,hh,Matrix.mul_one] at he
  exact (show S * R * Sᴴ * G = G * (S * R * Sᴴ) from by simpa only [Matrix.mul_assoc] using he)

theorem prefix_commutes (ht : 0 < t) {S : Matrix (Register k d) (Register k d) ℂ}
    (hu : Sᴴ * S = 1) (hp : PreservesPrefix T t S) (b : Bool) (n : ℕ) (c : ℤ) :
    let V := (W T t (principal t d))ᴴ * (S * atParameter T 0)
    Commute (proj k d b n c) (V * proj k d b n c * Vᴴ) := by
  let R := atParameter T 0 * proj k d b n c * (atParameter T 0)ᴴ
  have hc (u : ℕ) (h : u+1 < n) :
      Commute (S * R * Sᴴ) (side b (family t k d u)) := pushforward hu (hp b n c u h)
  simpa only [R,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc] using
    commutes_projector ht T _ hc c

end FourierSchur.PhaseLogPrefix

end
end

-- Init Halving
section

/-! # Equation (5.8) on the entire promised subspace

Labels of height at most r are common to the two alphabets j and c.
The row restriction keeps exactly the pairs of words on the first j
letters. Its adjoint implements zero extension back to the c letters. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open scoped Classical
namespace FourierSchur.InitHalving
open Tableaux HeckeFactor Matrix AlphabetRestriction
open HeckeEncoding (Labels principal principal_pos)
open HeckePermutation (changeOfBasis forward)
open AlphabetMask (Pair)
variable {k r j c : ℕ} {t : ℝ}

def jump (h : r ≤ j) (p : Labels k r) : Labels k j :=
  ⟨⟨p.1.val,p.1.property.trans h⟩,p.2⟩

theorem jump_injective (k : ℕ) (h : r ≤ j) :
    Function.Injective (jump (k:=k) h) := by
  intro p q e
  have he := congrArg (HeckePermutation.includeLabel (d:=j)) e
  exact HeckePermutation.include_injective he

def pair (h : j ≤ c) (p : Pair k j) : Pair k c :=
  (includeWord (Fin.castLE h) p.1,includeWord (Fin.castLE h) p.2)

theorem pair_injective (k : ℕ) (h : j ≤ c) :
    Function.Injective (pair (k:=k) h) := by
  intro p q e
  exact Prod.ext (include_injective (cast_strict h) (congrArg Prod.fst e))
    (include_injective (cast_strict h) (congrArg Prod.snd e))

def keep (h : j ≤ c) : Matrix (Pair k j) (Pair k c) ℂ :=
  (1 : Matrix (Pair k c) (Pair k c) ℂ).submatrix (pair h) id

theorem keep_mul {I : Type} (h : j ≤ c) (M : Matrix (Pair k c) I ℂ) :
    keep h * M = M.submatrix (pair h) id := by
  ext p i
  exact congrArg (fun D => D (pair h p) i) (Matrix.one_mul M)

theorem keep_iso (k : ℕ) (h : j ≤ c) :
    keep (k:=k) h * (keep (k:=k) h)ᴴ = 1 := by
  rw [keep_mul]
  ext p q
  change star ((1 : Matrix (Pair k c) (Pair k c) ℂ) (pair h q) (pair h p)) = _
  rw [Matrix.one_apply, Matrix.one_apply]
  by_cases e : q = p
  · rw [if_pos (congrArg (pair h) e), if_pos (Eq.symm e), star_one]
  · rw [if_neg ((pair_injective k h).ne e), if_neg (Ne.symm e), star_zero]

def block (hr : r ≤ j) (t : ℝ) : Matrix (Pair k j) (Labels k r) ℂ :=
  (encode k j t).submatrix id (jump hr)

theorem block_iso (k : ℕ) (hr : r ≤ j) (ht : 0 < t) :
    (block (k:=k) hr t)ᴴ * block (k:=k) hr t = 1 := by
  ext p q
  change ((encode k j t)ᴴ * encode k j t) (jump hr p) (jump hr q) = _
  rw [encode_iso k j ht]
  simp only [Matrix.one_apply,(jump_injective k hr).eq_iff]

theorem forward_block (k : ℕ) (hr : r ≤ j) (t : ℝ) :
    changeOfBasis k j t * block hr 1 = block hr t := by
  ext i p
  exact congrArg (fun D => D i (jump hr p)) (forward k j t)

def A (hr : r ≤ j) (hj : j ≤ c) (t : ℝ) : Matrix (Pair k c) (Labels k r) ℂ :=
  changeOfBasis k c t * block (hr.trans hj) 1

def B (hr : r ≤ j) (hj : j ≤ c) (t : ℝ) : Matrix (Pair k c) (Labels k r) ℂ :=
  (keep hj)ᴴ * (changeOfBasis k j t * block hr 1)

def scale (r : ℕ) (hj : j ≤ c) (t : ℝ) (p : Labels k r) : ℂ :=
  (coefficient p.1.val (principal t c) (Fin.castLE hj) : ℂ)

theorem A_iso (k : ℕ) (hr : r ≤ j) (hj : j ≤ c) (ht : 0 < t) :
    (A (k:=k) hr hj t)ᴴ * A (k:=k) hr hj t = 1 := by
  rw [A,forward_block,block_iso k _ ht]

theorem B_iso (k : ℕ) (hr : r ≤ j) (hj : j ≤ c) (ht : 0 < t) :
    (B (k:=k) hr hj t)ᴴ * B (k:=k) hr hj t = 1 := by
  rw [B,forward_block,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc,← Matrix.mul_assoc (keep (k:=k) hj),keep_iso,Matrix.one_mul,block_iso k _ ht]

theorem restrict_A (k : ℕ) (hr : r ≤ j) (hj : j ≤ c) (ht : 0 < t) :
    keep (k:=k) hj * A (k:=k) hr hj t =
      changeOfBasis k j t * block hr 1 * diagonal (scale (k:=k) r hj t) := by
  rw [A,forward_block,forward_block,keep_mul]
  ext ⟨x,y⟩ p
  rw [Matrix.mul_diagonal,mul_comm]
  exact column_restrict (cast_strict hj) ht (principal_pos ht c)
    (p.1.property.trans hr) (p.1.property.trans (hr.trans hj)) p.2.1 p.2.2 x y

theorem scale_real (k r : ℕ) (hj : j ≤ c) (t : ℝ) :
    (diagonal (scale (k:=k) r hj t))ᴴ = diagonal (scale (k:=k) r hj t) := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext p
  simp [scale]

theorem overlap (k : ℕ) (hr : r ≤ j) (hj : j ≤ c) (ht : 0 < t) :
    (A (k:=k) hr hj t)ᴴ * B (k:=k) hr hj t = diagonal (scale (k:=k) r hj t) := by
  rw [B,← Matrix.mul_assoc,← Matrix.conjTranspose_mul,restrict_A k hr hj ht,
    forward_block,Matrix.conjTranspose_mul,Matrix.mul_assoc,block_iso k hr ht,
    Matrix.mul_one,scale_real]

end FourierSchur.InitHalving

end
end

-- Init Slots
section

/-!
# Lemma 5.3. The regular action on an injective word

Fourier inversion in the actual Young orthogonal blocks gives the
matrix units. Evaluating those units on an injective word leaves just
one permutation, with the phase prescribed by (2.3).
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped Classical
namespace FourierSchur.InitSlots
open Tableaux HeckeTensor HeckeEncoding HeckeFactor HeckePermutation
open Matrix SlotBlocks Orthogonality

variable {k d : ℕ} {s : Shape k}

def groupElement (g : Perm k) : Blocks k :=
  fun a => complexify (YoungForm.young k).rho a g

def scale (s : Shape k) : ℂ :=
  weight (Fintype.card (SYT s)) (Fintype.card (Perm k))

theorem scale_ne (P : SYT s) : scale s ≠ 0 := by
  have : Nonempty (SYT s) := ⟨P⟩
  exact weight_ne_zero Fintype.card_ne_zero Fintype.card_ne_zero

theorem real_F (l : FourierLabel k) (g : Perm k) :
    star (F k l g) = F k l g := by
  change star (scale l.1 * ((YoungForm.young k).rho l.1 g l.2.1 l.2.2 : ℂ)) = _
  simp only [scale,weight,Complex.star_def,map_mul,Complex.conj_ofReal]
  rfl

theorem delta (P Q : SYT s) (a : Shape k) (R S : SYT a) :
    unit P Q a R S = (1 : Matrix (FourierLabel k) (FourierLabel k) ℂ)
      ⟨a,R,S⟩ ⟨s,P,Q⟩ := by
  rw [Matrix.one_apply]
  by_cases h : a = s
  · subst a
    simp [unit_self,Matrix.single_apply,eq_comm]
  · rw [unit_other P Q h,Matrix.zero_apply,if_neg]
    exact fun e => h (congrArg Sigma.fst e)

theorem fourier_unit (P Q : SYT s) :
    unit P Q = scale s • ∑ g : Perm k, (F k ⟨s,P,Q⟩ g) • groupElement g := by
  funext a
  ext R S
  apply mul_left_cancel₀ (scale_ne R)
  have h : scale a * unit P Q a R S = scale s * unit P Q a R S := by
    by_cases he : a = s
    · subst a
      rfl
    · rw [unit_other P Q he,Matrix.zero_apply,mul_zero,mul_zero]
  rw [h,delta,← (F_iso k).2,Matrix.mul_apply]
  simp only [Pi.smul_apply,Finset.sum_apply,Matrix.smul_apply,Matrix.sum_apply,
    smul_eq_mul,Finset.mul_sum,Matrix.conjTranspose_apply,real_F]
  apply Finset.sum_congr rfl
  intro g _
  change scale s * (scale a * groupElement g a R S * F k ⟨s,P,Q⟩ g) =
    scale a * (scale s * (F k ⟨s,P,Q⟩ g * groupElement g a R S))
  ring

theorem group_action (T : Realization k d) (g : Perm k) (x : words k d) :
    T.L 1 (groupElement g) *ᵥ x = slots g x := by
  apply (S k d).injective
  funext ⟨a,G,P⟩
  change readBlock G (S k d _) P = readBlock G (S k d _) P
  rw [intertwine_one (T.generated 1 one_pos) _ (T.generator 1 one_pos),slot_action]
  rfl

theorem group_entry (T : Realization k d) (g : Perm k) (x y : Word k d) :
    T.L 1 (groupElement g) x y = if x ∘ g = y then 1 else 0 := by
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply,slots,Pi.single_apply] using
    congrFun (group_action T g (Pi.single y 1)) x

def move (g : Perm k) (x : Word k d) : Word k d := x ∘ (g⁻¹ : Perm k)

theorem recover {x : Word k d} (hx : Function.Injective x) (g h : Perm k) :
    move g x ∘ h = x ↔ h = g := by
  constructor
  · intro e
    apply Equiv.ext
    intro i
    apply g.symm.injective
    rw [Equiv.symm_apply_apply]
    exact hx (congrFun e i)
  · rintro rfl
    funext i
    exact congrArg x (h.symm_apply_apply i)

theorem unit_entry (T : Realization k d) (P Q : SYT s) (g : Perm k)
    (x : Word k d) (hx : Function.Injective x) :
    T.L 1 (unit P Q) (move g x) x = scale s * F k ⟨s,P,Q⟩ g := by
  rw [fourier_unit,map_smul,map_sum]
  simp only [map_smul,Matrix.smul_apply,Matrix.sum_apply,group_entry,recover hx,
    smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem encode_entry (p : Labels k d) (g : Perm k) (x : Word k d) (hx : Function.Injective x) :
    encode k d 1 (move g x,x) p =
      (Real.sqrt (Fintype.card (SSYT p.1.val d)) : ℂ)⁻¹ *
        (scale p.1.val * F k (includeLabel p) g) := by
  simp [encode,W,Hecke.vec,Hecke.weighted,half,D,Matrix.mul_diagonal,Hecke.weight,
    Z,principal,unit_entry _ _ _ _ x hx,includeLabel]

end FourierSchur.InitSlots

end
end
