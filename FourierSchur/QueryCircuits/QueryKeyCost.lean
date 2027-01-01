import FourierSchur.QueryCircuits.QueryScanSort
import FourierSchur.CircuitPrimitives.TwistFlatChart
import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.Hecke.SuccessiveMeasurements
import FourierSchur.Arithmetic.ConditionalProbabilities
import FourierSchur.SchurTransform.TrimmingCircuit
import FourierSchur.Encodings.RectCorner
import FourierSchur.CircuitPrimitives.SmallAmplify
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.CircuitPrimitives.CountPhase
import FourierSchur.Uniformity.ReversibleEvaluation
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.Interactions.ApproximateDesigns
import FourierSchur.SchurTransform.LabelConversion
import FourierSchur.SchurTransform.MultisetShuffles
import FourierSchur.RowOperations.LastRow
import FourierSchur.Hecke.InitialState
import FourierSchur.CircuitPrimitives.DyadicFlag
import FourierSchur.Discretization.GridGroverInput
import FourierSchur.QueryCircuits.QueryCapacityPackBase
import FourierSchur.Fourier.CosetCircuits
import FourierSchur.Synthesis.DenseLibrary
import Mathlib.Analysis.InnerProductSpace.PiL2

-- Query Key Cost
section

/-! # Lemma 6.1. Uniform cubic logarithmic factor for the layer keys -/
set_option autoImplicit false
namespace FourierSchur.QueryKey
open RoutingCircuit

def size (n d : ℕ) := Nat.clog 2 (n+1) + Nat.clog 2 d + 3

theorem keyBits_le (n d : ℕ) : keyBits n d ≤ 3*size n d := by
  unfold keyBits size bits
  omega

theorem rate_le (n d k : ℕ) (hk : k ≤ Nat.clog 2 d) :
    rate n d k ≤ 100*(size n d)^3 := by
  let t := size n d
  have hw : bits d + 1 ≤ t := by unfold t size bits; omega
  have hk' : k ≤ t := by unfold t size; omega
  have hw₂ : (bits d + 1)^2 ≤ t^2 := Nat.pow_le_pow_left hw _
  have ht₂ : t ≤ t^2 := Nat.le_self_pow (by decide) _
  have ht₃ : t^2 ≤ t^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hs : stageFee (bits d) ≤ 48*t^2 := by
    unfold stageFee
    omega
  have hc : k * stageFee (bits d) ≤ 48*t^3 :=
    (Nat.mul_le_mul hk' hs).trans_eq (by ring)
  have he : keyBits n d ≤ 3*t := keyBits_le n d
  unfold rate tableFee choiceFee
  change _ ≤ 100*t^3
  omega

theorem encode_near_linear {n d k : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    (e : Fin n ≃ S) (row : Layer S d) (hk : k ≤ Nat.clog 2 d) :
    From (fun x : Fin n → Fin d => x) (encode e row k) (n * (100 * size n d ^ 3)) := by
  exact (encode_cost e row k).weaken (Nat.mul_le_mul_left _ (rate_le n d k hk))

end FourierSchur.QueryKey

end

-- Interaction Layer Route Fields
section

/-! Projection of a valid segment key onto the actual flag and interval
endpoints. The ignored index need not have a power-of-two alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace FourierSchur.InteractionLayerRoute
open QueryKey RoutingCircuit BitCircuit RoutingRecord
open RectMark (addr)
open LabelRankBits (toWord)
variable {A B : Type} [Encoding A] [Encoding B] {w d n j : ℕ}

theorem project {P : A → B} (s : Function.Surjective (code (A:=B)))
    (a : Fin (width B) → Fin (width A)) (ha : ∀ x, code x ∘ a = code (P x)) :
    From (fun x => addr x) P 0 := by
  let b := fun x : Word (width A) => RectMark.digits (width A) x ∘ a
  choose f h using fun x => s (b x)
  refine ⟨f,HasCost.rewire (fun i => Fin.cast (SortedJoin.width_word _).symm (a i)) (fun x => (h x).symm),?_⟩
  intro x
  apply Encoding.inj
  refine (h (addr x)).trans ?_
  change RectMark.digits (width A) (addr x) ∘ a = code (P x)
  rw [addr,Equiv.apply_symm_apply,ha]

theorem code_bijective (A : Type) [Encoding A] [Fintype A]
    (h : Fintype.card A = 2 ^ width A) : Function.Surjective (code (A:=A)) :=
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨Encoding.inj,by simp [Model.Bits,h]⟩).2

local instance finiteVec (w : ℕ) : Fintype (BitVec w) :=
  Fintype.ofEquiv _ (BitVec.equivFin (m:=w)).toEquiv.symm

theorem vector_card (w : ℕ) : Fintype.card (BitVec w) = 2^w := by
  simpa using Fintype.card_congr (BitVec.equivFin (m:=w)).toEquiv

theorem flag_projection (n d : ℕ) :
    From (fun x : Raw n d => addr x) (fun x => x.1.1) 0 := by
  let p := BitVec (bits d) × BitVec (bits d)
  refine project (code_bijective Bool (by decide))
    (fun i => Fin.castAdd (width p) (Fin.castAdd (width (Fin (n+1))) i)) ?_
  intro x
  funext i
  exact (Fin.append_left (code x.1) (code x.2) _).trans
    (Fin.append_left (code x.1.1) (code x.1.2) i)

theorem payload_projection (n d : ℕ) :
    From (fun x : Raw n d => addr x) (fun x => x.2) 0 := by
  refine project (code_bijective _ (by simp [vector_card,pow_add]))
    (Fin.natAdd (width (Bool × Fin (n+1)))) ?_
  intro x
  funext i
  exact Fin.append_right (code x.1) (code x.2) i

abbrev Fields (d : ℕ) := Bool × BitVec (bits d) × BitVec (bits d)

def fields (x : Raw n d) : Fields d := (x.1.1,x.2)

theorem fields_from (n d : ℕ) :
    From (fun x : Raw n d => addr x) fields 0 :=
  (flag_projection n d).pair (payload_projection n d)

def valBits (a : Word w) : BitVec w := BitVec.ofNat w a.val

theorem valBits_cost (w : ℕ) : HasCost (@valBits w) 0 := by
  refine HasCost.rewire (Fin.cast (SortedJoin.width_word w).symm) ?_
  intro a
  funext i
  rw [Function.comp_apply,SortedJoin.code_word]
  change a.val.testBit i.val = (valBits a).getLsbD i.val
  rw [← BitVec.testBit_toNat,valBits,BitVec.toNat_ofNat,Nat.mod_eq_of_lt a.isLt]

theorem valBits_toWord (a : BitVec w) : valBits (toWord a) = a := by
  apply BitVec.eq_of_toNat_eq
  rw [valBits,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (toWord a).isLt]
  rfl

end FourierSchur.InteractionLayerRoute

end
end

-- Seed Wrap
section

/-! # Lemma 6.3. Exact action of the tree wrapping matching pairs -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.SeedWrap
open PrefixCoordinates MixedConnection TwistTree TwoGroupsFrameSites SeedFrame SeedNeutral
open Finset TwoGroupsWeights TwoGroupsSibling
variable {k d : ℕ} [Nonempty (Fin d)] {l : List (Fin k)} {f : V k d}
  (h : ℝ) {t : TwistTree.Tree (univ : Finset (Fin d))}

def factors (h : ℝ) (d : ℕ) (j : Fin d) : ℂ := ((Real.exp (-Real.pi*h) : ℂ)⁻¹)^j.val

theorem step (ht : Ordered t) {r : Fin k} (hr : r ∉ l) (hl : l.Nodup)
    (hf : Spectator f (r::l)) :
    eval Prod.fst h t (wrap (r::l)) (state (r::l) 1 f) =
      scalar h d • ∑ j : Fin d, factors h d j •
        eval Prod.fst h t (wrap l) (outer l r f j j) := by
  have hin := inside hr hl hf
  have hW := cut_product Prod.fst h t (SeedNeutral.disjoint hr)
  have hL := cut_product Prod.fst h t (disjoint' hr)
  have he := complete (SeedNeutral.extend hr hf hin) (SeedNeutral.disjoint hr) hW ht
  rw [wrap,eval,eval,eval,eval,Site.support_node,leaf,leaf,one_mul,mul_one,vacuum hr]
  change (eval Prod.fst h t (wrap l) * cut Prod.fst h t (wrap l).support {(true,r)} *
    cut Prod.fst h t {(false,r)} (M r l)) (∑ j, outer l r f j j) = _
  rw [mul_apply_eq_comp,he,map_smul,map_sum]
  refine congrArg (fun x : V k d => scalar h d • x) (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul,mul_apply_eq_comp,SeedNeutral.fixed hr hl hf hL j j]
  rfl

theorem matched (ht : Ordered t) (hl : l.Nodup) (hf : Spectator f l) :
    eval Prod.fst h t (wrap l) (state l 1 f) =
      scalar h d ^ l.length • state l (factors h d) f := by
  induction l generalizing f with
  | nil =>
    rw [wrap,eval,List.length_nil,pow_zero,one_smul]
    change state [] 1 f = state [] (factors h d) f
    apply PiLp.ext
    simp [state_apply]
  | cons r l ih =>
    obtain ⟨hr,hl⟩ := List.nodup_cons.mp hl
    rw [step h ht hr hl hf,state_cons hr,List.length_cons,pow_succ',mul_smul]
    apply congrArg (fun x : V k d => scalar h d • x)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [outer,ih hl (spectator_fix hr (free_tail hf) j j),smul_comm]

end FourierSchur.SeedWrap

end
end

-- Seed Classical
section

/-! # Lemma 6.3. The classical image projector and the unweighted matching vector -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.SeedClassical
open Tableaux HeckeTensor HeckeEncoding PhaseLogHecke PhaseLogImage PhaseLogJucys
open PrefixCoordinates SeedFrame Matrix

variable {k d n u : ℕ} (T : Realization k d)

def pack (f : Register k d → ℂ) : V k d := WithLp.toLp 2 (f ∘ β k d)

def vec (M : Mat k d) : V k d := pack (Hecke.vec M)

def P : O k d := op k d (atParameter T 0 * (atParameter T 0)ᴴ)

theorem pack_apply (f : Register k d → ℂ) (x : Sites k → Fin d) :
    pack f x = f (β k d x) := rfl

theorem pack_injective : Function.Injective (pack (k:=k) (d:=d)) := by
  intro f g h
  funext w
  obtain ⟨x,rfl⟩ := (β k d).surjective w
  exact congrArg (fun v : V k d => v x) h

theorem pack_mul (M : Matrix (Register k d) (Register k d) ℂ) (f : Register k d → ℂ) :
    op k d M (pack f) = pack (M *ᵥ f) := by
  apply PiLp.ext
  intro x
  rw [op_apply,pack_apply]
  simp only [pack_apply,Equiv.apply_symm_apply]

theorem vec_left (B M : Mat k d) :
    op k d (left B) (vec M) = vec (B * M) := by
  rw [vec,pack_mul,left_action,vec]

theorem vec_one (k d : ℕ) : vec (1 : Mat k d) =
    state (List.finRange k) 1 (WithLp.toLp 2 fun _ => 1) := by
  apply PiLp.ext
  intro x
  change (1 : Mat k d) (fun i => x (false,i)) (fun i => x (true,i)) = _
  rw [Matrix.one_apply,state_apply]
  have he : (List.finRange k).toFinset = Finset.univ := by ext; simp
  rw [he]
  split
  next h => simp [pair,congrFun h]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [pair,hi]),zero_mul]

theorem vec_add (X Y : Mat k d) : vec (X + Y) = vec X + vec Y := rfl

theorem vec_smul (c : ℂ) (X : Mat k d) : vec (c • X) = c • vec X := rfl

theorem vec_sum {ι : Type*} [Fintype ι] (X : ι → Mat k d) :
    vec (∑ i, X i) = ∑ i, vec (X i) := by
  apply PiLp.ext
  intro x
  simp only [vec,pack_apply,Hecke.vec,Matrix.sum_apply,WithLp.ofLp_sum,Finset.sum_apply]

theorem P_star : star (P T) = P T := by
  rw [P,← map_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

theorem P_col (x : Labels k d) :
    P T (pack (PrefixTableau.col T x)) = pack (PrefixTableau.col T x) := by
  rw [P,pack_mul]
  congr 1
  funext w
  change (atParameter T 0 * (atParameter T 0)ᴴ * atParameter T 0) w x = _
  rw [Matrix.mul_assoc,PhaseLogHecke.isometry,Matrix.mul_one]
  rfl

theorem P_unit {s : Shape k} (U W : SYT s) :
    P T (vec (T.L 1 (unit U W))) = vec (T.L 1 (unit U W)) := by
  by_cases hs : height s ≤ d
  · let x : Labels k d := ⟨⟨s,hs⟩,U,W⟩
    have hc := P_col T x
    rw [PrefixTableau.col_eq] at hc
    let c := (Real.sqrt (Z s (principal 1 d)) : ℂ)⁻¹
    have hz : c ≠ 0 := by
      have hh := Z_pos s hs (principal 1 d) (fun _ => by simp [principal])
      unfold c
      exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hh).ne')
    change P T (c • vec (T.L 1 (unit U W))) = c • vec (T.L 1 (unit U W)) at hc
    rw [map_smul] at hc
    exact smul_right_injective _ hz hc
  · rw [T.unit_zero one_pos U W (lt_of_not_ge hs)]
    change P T 0 = 0
    exact map_zero _

theorem units_sum (k : ℕ) : (∑ s : Shape k, ∑ U : SYT s, unit U U) = 1 := by
  funext s
  rw [Finset.sum_apply,Finset.sum_eq_single s]
  · simp only [Finset.sum_apply,unit_self,Pi.one_apply]
    exact Matrix.sum_single_one
  · intro r _ hr
    simp [Finset.sum_apply,unit_other _ _ (Ne.symm hr)]
  · simp

theorem P_identity : P T (vec 1) = vec 1 := by
  have he : (1 : Mat k d) = ∑ s : Shape k, ∑ U : SYT s, T.L 1 (unit U U) := by
    simpa only [map_sum,map_one] using congrArg (T.L 1) (units_sum k).symm
  rw [he]
  simp only [vec_sum,map_sum,P_unit]

theorem commutes {R : O k d} (hr : star R = R)
    (h : ∀ x : Labels k d, P T (R (pack (PrefixTableau.col T x))) =
      R (pack (PrefixTableau.col T x))) : Commute R (P T) := by
  let M := (op k d).symm R
  have he : op k d M = R := (op k d).apply_symm_apply _
  let A := atParameter T 0
  have hm : (A * Aᴴ) * (M * A) = M * A := by
    ext w x
    have hh := h x
    rw [← he,P,pack_mul,pack_mul] at hh
    exact congrFun (pack_injective hh) w
  have hp : P T * (R * P T) = R * P T := by
    rw [← he,P,← map_mul,← map_mul]
    apply congrArg
    have hh := congrArg (· * Aᴴ) hm
    simpa only [A,Matrix.mul_assoc] using hh
  have ht := congrArg star hp
  rw [star_mul,star_mul,hr,P_star,mul_assoc] at ht
  exact hp.symm.trans ht

theorem classical (b : Bool) (u : ℕ) : Commute (G 1 k d b u) (P T) := by
  refine commutes T (G_star _ _ _ _ _) fun x => ?_
  rw [G,pack_mul,PrefixTableau.expand]
  have hsum {ι : Type} [Fintype ι] (a : ι → ℂ) (v : ι → Register k d → ℂ) :
      pack (∑ i, a i • v i) = ∑ i, a i • pack (v i) := by
    apply PiLp.ext
    intro z
    simp [pack_apply,WithLp.ofLp_sum,Finset.sum_apply]
  rw [hsum,map_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [map_smul,P_col]

end FourierSchur.SeedClassical

end
end

-- Hodge Port
section

/-! # Lemma 5.2. Converting variable length words to suffix-padded registers

The control stores the live length k of the retained word. Its reflection
inside Fin (N+1) recovers N-k, the length of the complementary word.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.HodgePort
open Tableaux Model NandCompiler BitCircuit RoutingCircuit
open HodgeCode (reg)
open HodgeData (Config)
open SchurFront (VarWord)
variable {N d v : ℕ}

def cost (N d v : ℕ) :=
  9000*SchurFront.overhead N d +
    (192*(13*Nat.clog 2 (N+1)+8) +
      3*(width (HodgeCode.Control N d v × Fin (N+1) × Word N (d+N)) +
         width (HodgeCode.Control N d v × Word N (d+N))))

theorem port {I : Type} (hN : 2 ≤ N) (hd : 2 ≤ d) (c : I → HodgeCode.Control N d v)
    (z : I → VarWord N d) (hl : From c (fun i => (z i).1) (13*Nat.clog 2 (N+1)+8)) :
    Reach (fun i => ket (join (code (c i)) (SchurFront.variableWord hd (z i).1 (z i).2)))
      (fun i => ket (code (c i,CosetPad.pad (Nat.le_of_lt_succ (z i).1.isLt) (z i).2)))
      (cost N d v) := by
  let r := fun i => CosetPad.pad (Nat.le_of_lt_succ (z i).1.isLt) (z i).2
  have hs := ((SchurFront.padded_reach N d hN hd).reindex z).left (fun i => code (c i))
  have h₁ : Reach
      (fun i => ket (join (code (c i)) (SchurFront.variableWord hd (z i).1 (z i).2)))
      (fun i => ket (code (c i,(z i).1,r i))) (9000*SchurFront.overhead N d) := by
    simp only [ShuffleLift.slot_ket,GridFlagAux.pack_turn] at hs
    simp only [GridFlagAux.code_pair]
    exact hs
  have a := From.self (fun i => (c i,(z i).1,r i))
  have b := From.self (fun i => (c i,r i))
  have h₂ := Reach.of_from (a.fst.pair a.snd.snd) (b.fst.pair ((b.fst.trans hl).pair b.snd))
  exact (h₁.trans h₂).mono (by simp [cost])

theorem input (N d v : ℕ) (hN : 2 ≤ N) (hd : 2 ≤ d) :
    Reach (fun p : Σ i : Config N d v, Word i.n d => ket (reg hd p.1.C p.1.hn p.2))
      (fun p => ket (code (p.1.C,CosetPad.pad p.1.hn p.2))) (cost N d v) := by
  let c := fun p : Σ i : Config N d v, Word i.n d => p.1.C
  let z := fun p : Σ i : Config N d v, Word i.n d =>
    (⟨⟨p.1.n,Nat.lt_succ_of_le p.1.hn⟩,p.2⟩ : VarWord N d)
  refine port hN hd c z ?_
  have he : (fun i => (z i).1) = fun i => (c i).1.rev := by
    funext p
    apply Fin.ext
    rw [Fin.val_rev]
    change p.1.n = N+1-(p.1.k+1)
    have h := p.1.size
    omega
  rw [he]
  exact ((From.self c).fst.map (RectWire.rev_cost N)).weaken (by omega)

theorem output (N d v : ℕ) (hN : 2 ≤ N) (hd : 2 ≤ d) :
    Reach (fun p : Σ i : Config N d v, Word i.k d => ket (reg hd p.1.C p.1.hk p.2))
      (fun p => ket (code (p.1.C,CosetPad.pad p.1.hk p.2))) (cost N d v) := by
  let c := fun p : Σ i : Config N d v, Word i.k d => p.1.C
  let z := fun p : Σ i : Config N d v, Word i.k d =>
    (⟨⟨p.1.k,Nat.lt_succ_of_le p.1.hk⟩,p.2⟩ : VarWord N d)
  exact port hN hd c z ((From.self c).fst.weaken (Nat.zero_le _))

theorem cost_le (hd : d ≤ N) (hv : v ≤ N) :
    cost N d v ≤ 50000*(N+1)*(Nat.clog 2 (N+1)+1) := by
  let a := Nat.clog 2 (N+1)
  have hp : 2*N ≤ 2^(a+1) := by
    rw [pow_succ]
    have hn : N+1 ≤ 2^a := Nat.le_pow_clog (by decide : 1 < 2) _
    omega
  have hd' : Nat.clog 2 (d+N) ≤ a+1 := Nat.clog_le_of_le_pow (by omega)
  have hv' : Nat.clog 2 (v+N) ≤ a+1 := Nat.clog_le_of_le_pow (by omega)
  have h₁ := Nat.mul_le_mul_left N hd'
  have h₂ := Nat.mul_le_mul_left N hv'
  have hw (n : ℕ) : width (Fin n) = Nat.clog 2 n := rfl
  simp only [cost,SchurFront.overhead,HodgeCode.Control,Word,width_product,width_function,
    Fintype.card_fin,hw,GateBounds.bits]
  unfold a at h₁ h₂
  nlinarith only [h₁,h₂,Nat.zero_le N,Nat.zero_le (Nat.clog 2 (N+1)),
    Nat.zero_le (N*Nat.clog 2 (N+1))]

end FourierSchur.HodgePort

end
end

-- Hodge Phase
section

/-! # D.3. Exact phase of the complementary pair
Compute both parities, apply their XOR as a phase and erase the workspace.
The control, two padded words, and all inactive entries are unchanged. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HodgePhase
open Tableaux hiding width
open RectSpec HodgeCode BitCircuit RoutingCircuit Model
open NandCompiler (ket)
open RefineSort (payload packed)
variable {N d v : ℕ}

abbrev Reg (N d v : ℕ) := HodgeCode.Control N d v × Word N (d+N) × Word N (d+N)
def input (p : Pair N d v) : Reg N d v := (p.C,p.Y,p.Z)
def per (N d v : ℕ) := 4*Nat.clog 2 (N+1)+7+length N d v * 3
def one (N d v : ℕ) := N*per N d v + SignSort.cost N (length N d v)
def fee (N d v : ℕ) := one N d v + one N d v + 1
def cost (N d v : ℕ) := 384*fee N d v + 3

theorem cost_le (hd : d ≤ N) (hv : v ≤ N) :
    cost N d v ≤ 1000000000*(N+1)*(Nat.clog 2 (N+1)+1)^3 := by
  let a := Nat.clog 2 (N+1)
  let L := a+1
  have h : Nat.clog 2 N ≤ a := Nat.clog_mono_right 2 (Nat.le_succ N)
  have hp : 2*N ≤ 2^L := by
    dsimp [L,a]
    rw [pow_succ]
    have hN := Nat.le_pow_clog (by decide : 1 < 2) (N+1)
    omega
  have hw : length N d v ≤ 2*L := by
    have hd' : Nat.clog 2 (d+N) ≤ L := Nat.clog_le_of_le_pow (by omega)
    have hv' : Nat.clog 2 (v+N) ≤ L := Nat.clog_le_of_le_pow (by omega)
    change Nat.clog 2 (v+N) + Nat.clog 2 (d+N) ≤ _
    omega
  have ht : a+1 ≤ L^3 := Nat.le_self_pow (by decide) _
  have h₁ := Nat.mul_le_mul_left (1000*N) (Nat.pow_le_pow_left
    (show length N d v + Nat.clog 2 N + 1 ≤ 3*L by unfold L at *; omega) 3)
  have h₂ := Nat.mul_le_mul_left N
    (show per N d v ≤ 20*L^3 by
      change 4*a+7+length N d v * 3 ≤ _
      unfold L at *
      omega)
  unfold cost fee one SignSort.cost
  change _ ≤ 1000000000*(N+1)*L^3
  nlinarith only [ht,h₁,h₂,Nat.zero_le N,Nat.zero_le a,Nat.zero_le (N*L^3)]

theorem flag (i : Fin N) :
    From (@input N d v) (fun p => decide (i.castSucc < p.C.1)) (4*Nat.clog 2 (N+1)+7) := by
  have hh := (From.self (@input N d v)).fst.fst
  have h : From (@input N d v) (fun _ => i.castSucc) 2 := ⟨_,HasCost.const _ _,fun _ => rfl⟩
  exact ((hh.pair h).map (fin_compare (N+1))).weaken (by omega)

theorem pack_cost (A : Type) [Encoding A] : HasCost (payload (P:=A)) 0 := by
  refine HasCost.rewire (f:=payload (P:=A)) (fun i => i) ?_
  intro x
  exact ((packed _).apply_symm_apply (code x)).symm

theorem parity_cost (x : ∀ p : Pair N d v, Word p.k d) (z : ∀ p : Pair N d v, Word p.n d)
    (hl : From input (fun p => CosetPad.pad p.hk (x p)) 0)
    (hr : From input (fun p => CosetPad.pad p.hn (z p)) 0) :
    From input (fun p => SignSort.parity (keys p (x p) (z p))) (one N d v) := by
  suffices hw : From input (fun p => keys p (x p) (z p)) (N*per N d v) from
    hw.map (SignSort.parity_cost _ _)
  apply From.tab
  intro i
  have h := (From.self (@input N d v)).fst.snd
  have hs := ((flag i).select ((h.fst.get i).pair (hl.get i))
    ((h.snd.fst.get i.rev).pair (hr.get i.rev))).map (pack_cost (CellCode N d v))
  obtain ⟨f,hf,he⟩ := hs
  refine ⟨f,hf,fun p => ?_⟩
  rw [he]
  change payload (if decide (i.castSucc < p.C.1) then
      (p.C.2.1 i,CosetPad.pad p.hk (x p) i) else
      (p.C.2.2.1 i.rev,CosetPad.pad p.hn (z p) i.rev)) = keys p (x p) (z p) i
  unfold keys read
  split <;> rfl

def bit (p : Pair N d v) :=
  SignSort.parity (keys p p.a p.b) ^^ SignSort.parity (keys p p.y p.z)

theorem bit_cost (N d v : ℕ) : From input (@bit N d v) (fee N d v) := by
  have h := From.self (@input N d v)
  have h₁ := parity_cost (N:=N) (d:=d) (v:=v) Pair.a Pair.b
    h.fst.snd.snd.snd.fst h.fst.snd.snd.snd.snd
  have h₂ := parity_cost (N:=N) (d:=d) (v:=v) Pair.y Pair.z h.snd.fst h.snd.snd
  exact (h₁.pair h₂).map (HasCost.binary (· ^^ ·))

theorem value (p : Pair N d v) :
    (if bit p then (-1:ℂ) else 1) = kernel p.m p.u p.a p.b p.y p.z := by
  rw [← kernel_eq,bit,phase,phase]
  cases SignSort.parity (keys p p.a p.b) <;>
    cases SignSort.parity (keys p p.y p.z) <;> simp

theorem bits_from {X A : Type} [Encoding A] {a : X → A} {b : X → Bool} {s : ℕ}
    (h : From a b s) : From (fun x => code (a x)) b s := by
  obtain ⟨f,⟨t,ht,q,hq⟩,hf⟩ := h
  let u : NandCompiler.Wires (width A) (width (Bits (width A))) :=
    fun i => loc (Fin (width A)) (width Bool) (i,⟨0,by exact Nat.zero_lt_one⟩)
  let p := BitCircuit.pull u q
  refine ⟨fun z => p.eval (code z) 0,⟨t,ht,p,?_⟩,?_⟩
  · intro z
    funext i
    have hi : i.val < 1 := i.isLt
    have hi' : i = 0 := Fin.ext (show i.val = 0 by omega)
    rw [hi']
    rfl
  · intro x
    have hu : code (code (a x)) ∘ u = code (a x) :=
      funext fun i => code_loc (code (a x)) i ⟨0,by exact Nat.zero_lt_one⟩
    change (BitCircuit.pull u q).eval (code (code (a x))) 0 = b x
    rw [BitCircuit.pull_eval,hu,hq,hf]
    rfl

theorem reach (N d v : ℕ) :
    Reach (fun p : Pair N d v => ket (code (p.C,CosetPad.pad p.hk p.y,CosetPad.pad p.hn p.z)))
      (fun p => kernel p.m p.u p.a p.b p.y p.z •
        ket (code (p.C,CosetPad.pad p.hk p.y,CosetPad.pad p.hn p.z))) (cost N d v) := by
  obtain ⟨u,hu,C,hC,he⟩ := SignPostPhase.phase _ _ (bits_from (bit_cost N d v))
  have h : u ≤ cost N d v := by unfold cost; omega
  refine ⟨width (Reg N d v)+u,Nat.le_add_right _ _,Nat.le_add_right _ _,
    Nat.add_le_add_left h _,Nat.add_le_add_left h _,C,hC,fun p => ?_⟩
  rw [ReachPad_add,map_smul,← value]
  exact he p

end FourierSchur.HodgePhase

end
end

-- Hodge Mate
section

/-! # D.3. Ordered suffixes correspond bijectively to ordered prefixes -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped Classical
namespace FourierSchur.HodgeData
open Tableaux RectSpec RectHodge HodgeOrbit HodgeCode
variable {N v d k n : ℕ} {m : Word k v} {u : Word n v}

abbrev Ordered (m : Word k v) (d : ℕ) := {x : Word k d // ordered m x}

theorem ordered_fill {a : Word k d} {b : Word n d} (hf : fills m u a b)
    (hm : Monotone m) (hu : Monotone u) (z : Ordered u d) :
    ∃! y : Ordered m d, fills m u y.val z.val := by
  have hz : Function.Injective (fun j => (u j,z.val j)) :=
    fun _ _ he => (strict hu z.property).injective (congrArg toLex he)
  obtain ⟨x,hx⟩ := complete hf hz
  obtain ⟨y,hy,p,rfl⟩ := representative hm (collision_free (RectHodge.flip hx))
  have h : fills m u y z.val := by
    have hi : m ∘ (p.val⁻¹ : Perm k) = m := by
      funext i
      exact (congrFun p.property (p.val.symm i)).symm.trans (congrArg m (p.val.apply_symm_apply i))
    have he : (y ∘ p.val) ∘ (p.val⁻¹ : Perm k) = y := by
      funext i
      exact congrArg y (p.val.apply_symm_apply i)
    have hh := RectHodge.flip (shifted (RectHodge.flip hx) ⟨p.val⁻¹,hi⟩)
    rw [show (⟨p.val⁻¹,hi⟩ : Stab m).val = p.val⁻¹ by rfl,he] at hh
    exact hh
  refine ⟨⟨y,hy⟩,h,?_⟩
  intro y' h'
  obtain ⟨q,hq⟩ := orbit (RectHodge.flip h') (RectHodge.flip h)
  have he := HodgeOrbit.injective d hm
    (show act (y',q) = act ((⟨y,hy⟩ : Ordered m d),⟨1,rfl⟩) from hq)
  exact congrArg Prod.fst he

namespace Config
variable (i : Config N d v)

def mate : Ordered i.u d ≃ Ordered i.m d where
  toFun z := (ordered_fill i.hf i.hm i.hu z).choose
  invFun y := (ordered_fill (RectHodge.flip i.hf) i.hu i.hm y).choose
  left_inv z := by
    have h := (ordered_fill i.hf i.hm i.hu z).choose_spec.1
    exact (ordered_fill (RectHodge.flip i.hf) i.hu i.hm _).unique
      (ordered_fill (RectHodge.flip i.hf) i.hu i.hm _).choose_spec.1 (RectHodge.flip h)
  right_inv y := by
    have h := (ordered_fill (RectHodge.flip i.hf) i.hu i.hm y).choose_spec.1
    exact (ordered_fill i.hf i.hm i.hu _).unique
      (ordered_fill i.hf i.hm i.hu _).choose_spec.1 (RectHodge.flip h)

theorem mate_full (z : Ordered i.u d) : fills i.m i.u (i.mate z).val z.val :=
  (ordered_fill i.hf i.hm i.hu z).choose_spec.1

def joined (z : Ordered i.u d) : HodgeCode.Pair N d v :=
  ⟨i.k,i.n,i.hk,i.hn,i.size,i.m,i.u,i.a,i.b,i.hm,i.hu,i.ha,i.hb,i.hf,
    (i.mate z).val,z.val,(i.mate z).property,z.property,i.mate_full z⟩

end Config

end FourierSchur.HodgeData

end
end

-- Rect Batch
section

/-! # Lemma 5.2. Coherent extension of the signed complement operation -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
open scoped Classical
namespace FourierSchur.RectBatch
open RectSpec HodgeData HodgeCode Model NandCompiler Tableaux RectShift
open COneCoherent (join_inj)
variable {N d v K : ℕ} {δ : ℝ} {I : Type} [Fintype I]

abbrev Batch (N d v : ℕ) :=
  {f : ∀ i : Config N d v, Word i.n d → ℂ // ∀ i, alt i.u (f i)}

def start (hd : 2 ≤ d) (f : Batch N d v) :=
  ∑ i, ∑ z, f.val i z • ket (reg hd i.C i.hn z)

def finish (hd : 2 ≤ d) (f : Batch N d v) :=
  ∑ i, ∑ y, hodge i.m i.u i.a i.b (f.val i) y • ket (reg hd i.C i.hk y)

theorem energy (hd : 2 ≤ d) (r : Config N d v → ℕ) (hr : ∀ i, r i ≤ N)
    (f : ∀ i, Word (r i) d → ℂ) :
    ‖∑ i, ∑ z, f i z • ket (reg hd i.C (hr i) z)‖^2 = ∑ i, ∑ z, ‖f i z‖^2 := by
  let p : (Σ i, Word (r i) d) → _ := fun q => reg hd q.1.C (hr q.1) q.2
  have hi : Function.Injective p := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have he : i = j := Config.injective (BitCircuit.Encoding.inj (join_inj h).1)
    subst j
    have hh := BitCircuit.Encoding.inj (join_inj (join_inj h).2).2
    have he : x = y := by
      funext l
      have e := congrFun hh (l.castLE (hr i))
      simpa [SchurFront.zeroWord] using e
    rw [he]
  have h := congrArg (· ^ 2) (ShuffleLift.norm_basis p hi (fun q => f q.1 q.2))
  conv_rhs at h => rw [PiLp.norm_sq_eq_of_L2]
  rw [Fintype.sum_sigma,Fintype.sum_sigma] at h
  exact h

theorem input_norm (hd : 2 ≤ d) (f : Batch N d v) :
    ‖start hd f‖^2 = ∑ i, ∑ z, ‖f.val i z‖^2 :=
  energy hd Config.n Config.hn f.val

theorem output_norm (hd : 2 ≤ d) (f : Batch N d v) : ‖finish hd f‖ = ‖start hd f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [finish,energy hd Config.k Config.hk,input_norm]
  exact Finset.sum_congr rfl fun i _ => RectHodge.norm_sq i.hf (f.property i)

def combine (f : I → Batch N d v) (a : I → ℂ) : Batch N d v :=
  ⟨fun i z => ∑ j, a j * (f j).val i z,by
    intro i p hp z
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [(f j).property i p hp,mul_left_comm]⟩

theorem start_sum (hd : 2 ≤ d) (f : I → Batch N d v) (a : I → ℂ) :
    start hd (combine f a) = ∑ j, a j • start hd (f j) := by
  simp only [start,combine,Finset.smul_sum,Finset.sum_smul,smul_smul]
  rw [Finset.sum_comm (s:=Finset.univ (α:=I))]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem finish_sum (hd : 2 ≤ d) (f : I → Batch N d v) (a : I → ℂ) :
    finish hd (combine f a) = ∑ j, a j • finish hd (f j) := by
  have he (i : Config N d v) (y : Word i.k d) :
      hodge i.m i.u i.a i.b ((combine f a).val i) y =
      ∑ j, a j * hodge i.m i.u i.a i.b ((f j).val i) y := by
    simp only [hodge,combine,Finset.sum_mul,← mul_div_assoc,Finset.mul_sum,mul_assoc,
      ← Finset.sum_div]
    rw [Finset.sum_comm]
  simp only [finish,he,Finset.smul_sum,Finset.sum_smul,smul_smul]
  rw [Finset.sum_comm (s:=Finset.univ (α:=I))]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem lift (hd : 2 ≤ d)
    (h : Close (source (N:=N) (v:=v) hd) (target hd) K δ) :
    Move (start (N:=N) (v:=v) hd) (finish hd) K δ := by
  obtain ⟨T,hn,hm,c,hc,he⟩ := h.routed
  constructor
  · intro J _ f a
    rw [← start_sum,← finish_sum,output_norm]
  · refine ⟨T,hn,hm,c,hc,?_⟩
    intro J _ f a
    rw [← start_sum,← finish_sum]
    let b := combine f a
    refine scale hn hm c (output_norm hd b).symm ?_
    intro z hz
    let w := combine (fun _ : Unit => b) (fun _ => z)
    have hs : start hd w = z • start hd b := by
      unfold w; rw [start_sum,Fintype.sum_unique]
    have ht : finish hd w = z • finish hd b := by
      unfold w; rw [finish_sum,Fintype.sum_unique]
    have hw : ∑ i, ∑ u, ‖w.val i u‖^2 = 1 := by
      rw [← input_norm hd,hs,hz,one_pow]
    rw [← hs,← ht]
    exact he ⟨w.val,w.property,hw⟩

def single (i : Config N d v) (f : Word i.n d → ℂ) (ha : alt i.u f) : Batch N d v :=
  ⟨Pi.single i f,by
    intro j
    by_cases he : j = i
    · subst j
      simpa only [Pi.single_eq_same] using ha
    rw [Pi.single_eq_of_ne he]
    intro p _ x
    simp⟩

theorem single_start (hd : 2 ≤ d) (i : Config N d v) (f : Word i.n d → ℂ) (ha : alt i.u f) :
    start hd (single i f ha) = ∑ z, f z • ket (reg hd i.C i.hn z) := by
  rw [start,Finset.sum_eq_single i]
  · simp only [single,Pi.single_eq_same]
  · intro j _ hj
    simp [single,Pi.single_eq_of_ne hj]
  · simp

theorem single_finish (hd : 2 ≤ d) (i : Config N d v) (f : Word i.n d → ℂ) (ha : alt i.u f) :
    finish hd (single i f ha) =
      ∑ y, hodge i.m i.u i.a i.b f y • ket (reg hd i.C i.hk y) := by
  rw [finish,Finset.sum_eq_single i]
  · simp only [single,Pi.single_eq_same]
  · intro j _ hj
    simp [single,Pi.single_eq_of_ne hj,hodge]
  · simp

end FourierSchur.RectBatch

end
end

-- Rect Image
section

/-! # Lemma 5.2. The rectangular Hodge transformation has positive phase -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical
namespace FourierSchur.RectImage
open Tableaux RectSpec RectTrace HeckeTensor HeckeCharacter Matrix
variable {k n d v : ℕ} {r : Shape k} {P : SYT r} {hd : height r ≤ d}
  {hv : width r ≤ v} (L : Layout n P hd hv)

def blocks := cols L.C hv
def tail := suffix (k:=k) (n:=n) (cols L.S L.wr)
def bottom := suffix (k:=k) (n:=n) (rows L.S L.hr)

def stage : Mat k d :=
  Matrix.of fun x y => hodge (blocks L) (tail L) (rows L.C hd) (bottom L)
    (fun z => schur L.S L.hr (Fin.append x z)) y

theorem perfect : full (Fin.append (blocks L) (tail L)) (Fin.append (rows L.C hd) (bottom L)) := by
  have h := L.complete.comp L.π.symm.bijective
  rw [← L.columns,← L.letters] at h
  simpa [full,Function.comp_def,blocks,tail,bottom] using h

theorem reorder_T (y : Word k d) (z : Word n d) :
    schur L.T L.hr ((Fin.append y z) ∘ L.π) =
    schur L.T L.hr (rows L.T L.hr) *
      kernel (blocks L) (tail L) (rows L.C hd) (bottom L) y z := by
  have ha : alt (Fin.append (blocks L) (tail L)) (fun x => schur L.T L.hr (x ∘ L.π)) := by
    apply reorder
    unfold blocks tail
    rw [L.columns]
    exact RectDet.alternating _ _ _ L.tm
  have h := RectDet.formula (perfect L) ha (Fin.append y z)
  unfold bottom at h
  rw [L.letters] at h
  exact h

theorem norm : ∑ x, ∑ y, ‖stage L x y‖^2 = 1 := by
  calc
    _ = ∑ x : Word k d, ∑ z : Word n d, ‖schur L.S L.hr (Fin.append x z)‖^2 := by
      apply Finset.sum_congr rfl
      intro x _
      exact RectHodge.norm_sq (perfect L) (RectDet.tail_alt P hd hv L x)
    _ = 1 := by
      have h := norm_schur L.S L.hr
      rw [← Equiv.sum_comp (asPair k n d), Fintype.sum_prod_type] at h
      exact h

theorem center :
    ∃ c : ℝ, 0 < c ∧ stage L (rows P hd) (rows L.C hd) = (c:ℂ) := by
  obtain ⟨a,ha,ea⟩ := RectPhase.phase_pos L.hr L.S
  let t := (Fintype.card (Stab (tail L)):ℝ)
  have ht : 0 < t := by unfold t; exact_mod_cast positive (tail L)
  have hr : Fin.append (rows P hd) (bottom L) = rows L.S L.hr := by
    funext i
    obtain ⟨j|j,rfl⟩ := finSumFinEquiv.surjective i
    · exact (Fin.append_left _ _ j).trans (L.initial j).symm
    · exact Fin.append_right _ _ _
  have ep : schur L.S L.hr (rows L.S L.hr) = (a:ℂ) := ea
  refine ⟨a*t/factor (blocks L) (tail L),div_pos (mul_pos ha ht) (factor_pos _ _),?_⟩
  rw [stage,Matrix.of_apply,RectHodge.base (perfect L) (RectDet.tail_alt P hd hv L (rows P hd)),hr,ep]
  simp [t]

theorem alternating : RectCorner.RightAlt L.C (stage L) := by
  intro i j hij hm x y
  have h : blocks L i = blocks L j := Fin.ext (congrArg (@Fin.val k) hm)
  have he : blocks L ∘ Equiv.swap i j = blocks L := by simpa using stabilizes_swap h
  have hs : sign (Equiv.swap i j) = -1 := by
    have hn : i ≠ j := by omega
    simp [sign,Equiv.Perm.sign_swap hn]
  have hq := RectHodge.alternating (perfect L) (RectDet.tail_alt P hd hv L x)
    (Equiv.swap i j) he y
  rw [hs,neg_one_mul] at hq
  exact hq

theorem contraction (x y : Word k d) :
    stage L x y =
      (factor (blocks L) (tail L) * star (schur L.T L.hr (rows L.T L.hr)))⁻¹ *
        ∑ z : Word n d, lift (k+n) d 1 (unit L.S L.T)
          (Fin.append x z) ((Fin.append y z) ∘ L.π) := by
  obtain ⟨a,ha,ea⟩ := RectPhase.phase_pos L.hr L.T
  have hp : schur L.T L.hr (rows L.T L.hr) = (a:ℂ) := ea
  have ht : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hs : (factor (blocks L) (tail L):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (factor_pos _ _).ne'
  rw [stage,Matrix.of_apply,hodge,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [RectCorner.rectangle_unit _ _ _ _ L.complete,reorder_T,hp,star_mul,
    show star (kernel (blocks L) (tail L) (rows L.C hd) (bottom L) y z) = _ from
      real _ _ _,Complex.star_def,Complex.conj_ofReal]
  field_simp
  rfl

theorem stage_eq : stage L = W1 P L.C hd := by
  apply fix_phase P L.C hd _ _ (norm L) (center L)
  · exact W1_pos _ _ hd (RectPhase.phase_pos hd P) (RectPhase.phase_pos hd L.C)
      (RectPhase.off hd P)
  · exact RectCorner.corner hd L.S L.T P L.C L.starts (RectColumn.unique L.C L.cm)
      L.π _ _ (contraction L) (alternating L)

end FourierSchur.RectImage

end
end

-- Threshold Pullback
section

/-! # Residual prefix pullbacks for every threshold, Lemma D.4

Entrywise evaluation of the actual pullback U* P U through (5.6).
The length of the residual prefix depends on the recorded mask.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.ThresholdPullback
open HeckeTensor HeckeCharacter HeckeEncoding HeckeFactor Matrix ThresholdBasis
open ThresholdProject ThresholdTrace
open ResidualTrace (select)
open AlphabetMask (Pair Paired Tag Mask)
open Tableaux (Word)
open HeckeSplit (Residual)
open PathMarginals (marginal prefixPath side amplitude)

variable {k n r d c m : ℕ} {t : ℝ}
variable (C : AlphabetMask.Cut r d c)

def appendWords (k n c : ℕ) : Word k c × Word n c ≃ Word (k+n) c where
  toFun p := Fin.append p.1 p.2
  invFun x := (x ∘ Fin.castAdd n, x ∘ Fin.natAdd k)
  left_inv p := by
    apply Prod.ext <;> funext i <;> simp
  right_inv x := Fin.append_castAdd_natAdd

theorem insert_append (x u : Word k c) (y : Word n c) :
    BottomPrefix.insert (Fin.append x y) u = Fin.append u y := by
  funext i
  obtain ⟨j|j,rfl⟩ := finSumFinEquiv.surjective i
  · change BottomPrefix.insert (Fin.append x y) u (Fin.castAdd n j) = Fin.append u y (Fin.castAdd n j)
    rw [Fin.append_left]
    exact BottomPrefix.insert_cast _ u (Nat.le_add_right k n) j
  · change BottomPrefix.insert (Fin.append x y) u (Fin.natAdd k j) = Fin.append u y (Fin.natAdd k j)
    simp [BottomPrefix.insert]

theorem orient_sum (b : Bool) (F : Pair k c → ℂ) :
    ∑ w, F w = ∑ x, ∑ y, F (orient b x y) := by
  rw [Fintype.sum_prod_type]
  cases b
  · rfl
  · rw [Finset.sum_comm]
    rfl

theorem split_sum (k n : ℕ) (b : Bool) (F : Pair (k+n) c → ℂ) :
    ∑ w, F w = ∑ u : Slot k r, ∑ z : Word u.1.val d, ∑ h : Word n c, ∑ y : Word (k+n) c,
      F (orient b (Fin.append (Hecke.fill C.l C.r u.2.val z) h) y) := by
  rw [orient_sum b,← Equiv.sum_comp (appendWords k n c),Fintype.sum_prod_type,
    ← Equiv.sum_comp (AlphabetMask.unpack C k),Fintype.sum_sigma,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  rfl

theorem side_encode (b : Bool) (x y : Word k c) (p : Labels k c) :
    side b (amplitude t p) x y = encode k c t (orient b x y) p := by
  cases b <;> rfl

theorem marginal_entry (k n : ℕ) (t : ℝ) (b : Bool) (i j : Labels (k+n) c)
    (x z : Word k c) :
    marginal k n t b j i x z = ∑ h : Word n c, ∑ y : Word (k+n) c,
      encode (k+n) c t (orient b (Fin.append x h) y) j *
      star (encode (k+n) c t (orient b (Fin.append z h) y) i) := by
  simp only [marginal,HeckeInitialTrace.traceSuffix_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,side_encode]

theorem evaluate_append (k n : ℕ) (t : ℝ) (b : Bool) (a : Fin d → ℕ)
    (i : Labels (k+n) c) (w : Slot k r) (z : Word w.1.val d) (h : Word n c)
    (y : Word (k+n) c) :
    filtered C k n t b a (orient b (Fin.append (Hecke.fill C.l C.r w.2.val z) h) y) i =
      ∑ u : Word w.1.val d, lift w.1.val d t (select w.1.val a) z u *
        encode (k+n) c t (orient b (Fin.append (Hecke.fill C.l C.r w.2.val u) h) y) i := by
  have he : MaskPrefix.front k n (Fin.append (Hecke.fill C.l C.r w.2.val z) h) =
      Hecke.fill C.l C.r w.2.val z := by
    funext j
    exact Fin.append_left _ _ _
  rw [filtered_orient,evaluate_mask C _ _ _ _ _ _ _ _ _ _ (Nat.le_of_lt_succ w.1.isLt) he]
  simp_rw [insert_append]

theorem measure_eq (k n : ℕ) (t : ℝ) (b : Bool) (a : Fin d → ℕ) (i j : Labels (k+n) c) :
    measure C t a (marginal k n t b j i) =
      ∑ w, star (encode (k+n) c t w i) * filtered C k n t b a w j := by
  rw [split_sum C k n b,ThresholdTrace.measure]
  apply Finset.sum_congr rfl
  intro w _
  rw [Matrix.trace]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Matrix.diag_apply,Matrix.mul_apply,compress,Matrix.submatrix_apply,
    marginal_entry,evaluate_append,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => ?_
  ring

theorem projection_idem (k n r : ℕ) (b : Bool) (a : Fin d → ℕ) :
    IsIdempotentElem (projection k n r b a) := by
  rw [isIdempotentElem_iff,projection,diagonal_mul_diagonal]
  congr 1
  funext x
  simp [ThresholdProject.weight]

theorem projection_star (k n r : ℕ) (b : Bool) (a : Fin d → ℕ) :
    (projection k n r b a)ᴴ = projection k n r b a := by
  rw [projection,diagonal_conjTranspose]
  congr 1
  funext x
  simp [ThresholdProject.weight,apply_ite star]

theorem through_split (ht : 0 < t) (k n : ℕ) (b : Bool) (a : Fin d → ℕ) :
    (U C (k+n) t)ᴴ * (projection k n r b a * U C (k+n) t) = pullback C k n t b a := by
  ext i j
  rw [pullback,Matrix.of_apply,measure_eq,filtered_sum C ht]

/-- Lemma D.4 for any interval cut, both words and every prefix. The
scalar on the diagonal depends on the selected original prefix shape. -/
theorem lemma_D_4 (ht : 1 < t) (k n : ℕ) (b : Bool) (a : Fin d → ℕ)
    (ha : Antitone a) :
    (U C (k+n) t)ᴴ * projection k n r b a * U C (k+n) t =
      diagonal (fun p => law C t (ResidualLaw.weights (t⁻¹^2) c) a (prefixPath k n b p).1) := by
  rw [Matrix.mul_assoc,through_split C (zero_lt_one.trans ht),diagonal_pullback C ht k n b a ha]

/-- The one-letter probability identities use the same projection as the
arbitrary-threshold theorem. -/
theorem one_letter (E : AlphabetMask.Cut 1 d (d+1)) (ht : 0 < t)
    (k n : ℕ) (b : Bool) (a : Fin d → ℕ) :
    (U E (k+n) t)ᴴ * projection k n 1 b a * U E (k+n) t =
      ResidualPrefixes.pullback E k n t b a := by
  rw [Matrix.mul_assoc,through_split E ht]
  rfl

end FourierSchur.ThresholdPullback

end
end

-- Query Capacity Pack Core
section

/-! # Section 6.1. Exact clean compilation from letters to paired records
The retained time bits bypass every gate. The price therefore includes
neither the dimension of a reference system nor the number of terms in
the superposition. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FourierSchur.QueryCapacityPack
open BitCircuit RoutingCircuit RoutingRecord LabelRankBits Model NandCompiler QueryPhysical
variable {n d w t K H : ℕ}

abbrev Seq (n d : ℕ) := Fin n → Fin d
abbrev Meta (n w : ℕ) := QueryScan.Input n w × Marks n
abbrev Bundle (n d w : ℕ) := Meta n w × Raw n (Nat.clog 2 d)

def digits (u : Seq n d) (i : Fin n) := widen (u i)
def annotations (z : QueryScan.Input n w) : Meta n w := (z,QueryScan.marks z)

def bundle (key : Seq n d → QueryScan.Input n w) (u : Seq n d) : Bundle n d w :=
  (annotations (key u),output (QueryScan.marks (key u)) (digits u))

theorem digits_cost (n d : ℕ) : From (fun u : Seq n d => u) digits 0 := by
  apply From.wires
  intro i
  exact ((From.self _).get i).map (widen_cost d)

theorem bundle_cost {key : Seq n d → QueryScan.Input n w}
    (hk : From (fun u => u) key K)
    (hs : From (fun z : QueryScan.Input n w => z) QueryScan.marks H) :
    From (fun u => u) (bundle key) (K+H+forward n (Nat.clog 2 d)) := by
  have hm : From (fun u => u) (fun u => annotations (key u)) (K+H) :=
    hk.trans ((((From.self _).pair hs).restrict key).weaken (by omega))
  let f := fun u => (annotations (key u),digits u)
  have hf : From (fun u => u) f (K+H) := hm.pair (digits_cost n d)
  have r := From.self f
  have h := (r.fst.snd.pair r.snd).trans
    ((output_cost n (Nat.clog 2 d)).restrict (fun u => ((f u).1.2,(f u).2)))
  exact hf.trans ((r.fst.pair h).weaken (by omega))

def backCost (n d : ℕ) :=
  backward n (Nat.clog 2 d) + n*(7*Nat.clog 2 d+9)

theorem recover_cost (hd : 0 < d) (key : Seq n d → QueryScan.Input n w) :
    From (bundle key) (fun u => u) (backCost n d) := by
  let p := fun u => ((bundle key u).1.2,(bundle key u).2)
  have r := From.self (bundle key)
  have h : From (bundle key) digits (backward n (Nat.clog 2 d)) := by
    have h := (r.fst.snd.pair r.snd).trans ((unpack_cost _ _).restrict p)
    have he (u : Seq n d) : unpack (p u).1 (p u).2 = digits u :=
      unpack_output (valid (key u)) (digits u)
    simp only [he,zero_add] at h
    exact h
  refine h.trans (t:=n*(7*Nat.clog 2 d+9)) ?_
  apply From.tab
  intro i
  have h' := ((From.self (@digits n d)).get i).map (narrow_cost hd)
  simp only [digits,narrow_widen,zero_add] at h'
  exact h'

def rawFee (n d w K H : ℕ) :=
  192*(K+H+forward n (Nat.clog 2 d)+backCost n d) +
    3*(width (Seq n d)+width (Bundle n d w))

def records (key : Seq n d → QueryScan.Input n w) (τ : Bits t) (u : Seq n d) :
    RecordSet n (bits (Nat.clog 2 d)) (t+width (Meta n w)) :=
  let ℓ := layout (valid (key u)) (digits u)
  (join τ (code (annotations (key u))), ℓ, ℓ.value)

theorem initial_eq (key : Seq n d → QueryScan.Input n w) (τ : Bits t) (u : Seq n d) :
    initial (records key τ u) =
      join (join τ (code (annotations (key u)))) (code ((bundle key u).2)) := by
  change join _ (code (CapacityInput.input (layout (valid (key u)) (digits u)))) = _
  rw [layout_input]
  rfl

theorem join_at {a b : ℕ} (x : Bits a) (y : Bits b) (i : Fin (a+b)) :
    join x y i = if h : i.val < a then x ⟨i.val,h⟩ else y ⟨i.val-a,by omega⟩ := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a+b)).surjective i
  cases j with
  | inl j =>
    change join x y (left a b j) = if h : j.val < a then x ⟨j.val,h⟩ else y ⟨j.val-a,by omega⟩
    rw [join_left,dif_pos j.isLt]
  | inr j =>
    change join x y (right a b j) = if h : a+j.val < a then x ⟨a+j.val,h⟩ else y ⟨a+j.val-a,by omega⟩
    rw [join_right,dif_neg (by omega)]
    simp

theorem assoc {a b c N : ℕ} (h : a+(b+c) ≤ N) (g : a+b+c ≤ N)
    (x : Bits a) (y : Bits b) (z : Bits c) :
    ReachPad h (ket (join x (join y z))) = ReachPad g (ket (join (join x y) z)) := by
  rw [ReachPad_ket,ReachPad_ket]
  congr 1
  funext i
  simp only [join_at]
  split_ifs <;> first | rfl | omega | (congr 1; exact Fin.ext (by simp only; omega))

theorem code_bundle (key : Seq n d → QueryScan.Input n w) (u : Seq n d) :
    code (bundle key u) = join (code (annotations (key u))) (code (bundle key u).2) :=
  GridFlagAux.code_pair _ _

theorem add_controls {X : Type} {a b c G : ℕ} {x : X → Bits a}
    {y : X → Bits b} {z : X → Bits c}
    (h : Reach (fun i => ket (x i)) (fun i => ket (join (y i) (z i))) G)
    (f : X → Bits t) :
    Reach (fun i => ket (join (f i) (x i)))
      (fun i => ket (join (join (f i) (y i)) (z i))) G := by
  have h' := h.left f
  simp only [ShuffleLift.slot_ket,GridFlagAux.pack_turn] at h'
  obtain ⟨N,hx,hy,hn,hm,circ,hc,e⟩ := h'
  have g : t+b+c ≤ N := by omega
  refine ⟨N,hx,g,hn,by omega,circ,hc,fun i => ?_⟩
  exact (e i).trans (assoc hy g (f i) (y i) (z i))

theorem on_words (hd : 0 < d) {key : Seq n d → QueryScan.Input n w}
    (hk : From (fun u => u) key K)
    (hs : From (fun z : QueryScan.Input n w => z) QueryScan.marks H) (t : ℕ) :
    Reach (fun i : Bits t × Seq n d => ket (join i.1 (code i.2)))
      (fun i => ket (initial (records key i.1 i.2))) (rawFee n d w K H) := by
  have h := Reach.of_from (bundle_cost hk hs) (recover_cost hd key)
  have hv : Reach (fun i : Bits t × Seq n d => ket (code i.2))
      (fun i => ket (join (code (annotations (key i.2))) (code (bundle key i.2).2)))
      (rawFee n d w K H) := by
    have hv := h.reindex (fun i : Bits t × Seq n d => i.2)
    simp only [code_bundle] at hv
    exact hv
  simp only [initial_eq]
  exact add_controls hv (fun i => i.1)

theorem coherent_raw {X I : Type} [Fintype I] (hd : 0 < d)
    {key : Seq n d → QueryScan.Input n w} (hk : From (fun u => u) key K)
    (hs : From (fun z : QueryScan.Input n w => z) QueryScan.marks H)
    (time : X → I → Bits t) (u : X → I → Seq n d) (β : X → I → ℂ) :
    Reach (fun x => ∑ i, β x i • ket (join (time x i) (code (u x i))))
      (packedState (fun x i => records key (time x i) (u x i)) β) (rawFee n d w K H) := by
  have h := (on_words hd hk hs t).reindex
    (fun z : Σ _ : X, I => (time z.1 z.2,u z.1 z.2))
  exact Reach.sum (J:=fun _ : X => I) h β

end FourierSchur.QueryCapacityPack

end
end

-- Query Segments Conjugate
section

/-! # Conjugated physical queries use exactly the same wires and number of gates -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.QuerySegmentsConjugate
open Model QueryPhysical
open scoped ComplexConjugate

variable {I : Type*} {n a k B : ℕ}

def bar (v : EuclideanSpace ℂ I) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 (fun i => conj (v i))

theorem bar_apply (v : EuclideanSpace ℂ I) (i : I) : bar v i = conj (v i) := rfl

theorem bar_zero : bar (0 : EuclideanSpace ℂ I) = 0 := by ext; simp [bar_apply]
theorem bar_twice (v : EuclideanSpace ℂ I) : bar (bar v) = v := by ext; simp [bar_apply]
theorem bar_add (u v : EuclideanSpace ℂ I) : bar (u+v) = bar u + bar v := by
  ext; simp [bar_apply]
theorem bar_sub (u v : EuclideanSpace ℂ I) : bar (u-v) = bar u - bar v := by
  ext; simp [bar_apply]
theorem bar_smul (c : ℂ) (v : EuclideanSpace ℂ I) : bar (c • v) = conj c • bar v := by
  ext; simp [bar_apply]
theorem bar_norm [Fintype I] (v : EuclideanSpace ℂ I) : ‖bar v‖ = ‖v‖ := by
  simp [EuclideanSpace.norm_eq,bar_apply]

def mirrored (U : UnitaryOn k) : UnitaryOn k where
  toFun v := bar (U (bar v))
  invFun v := bar (U.symm (bar v))
  left_inv v := by simp only [bar_twice,LinearIsometryEquiv.symm_apply_apply]
  right_inv v := by simp only [bar_twice,LinearIsometryEquiv.apply_symm_apply]
  map_add' u v := by simp only [bar_add,map_add]
  map_smul' c v := by simp [bar_smul]
  norm_map' v := by change ‖bar (U (bar v))‖ = ‖v‖; rw [bar_norm,U.norm_map,bar_norm]

def gate (g : Gate n) : Gate n := {g with U := mirrored g.U}

theorem split_bar (l : Model.Layout n k a) (v : Space n) (r : Bits a) :
    split l (bar v) r = bar (split l v r) := rfl

theorem act_bar (g : Gate n) (v : Space n) :
    (gate g).act (bar v) = bar (g.act v) := by
  apply (split g.wires).injective
  apply PiLp.ext
  intro r
  change split g.wires (extend g.wires (mirrored g.U) (bar v)) r =
    split g.wires (bar (extend g.wires g.U v)) r
  rw [extend_block,split_bar,split_bar,extend_block]
  exact congrArg (fun z => bar (g.U z)) (bar_twice _)

theorem run_bar (c : Circuit n) (v : Space n) : run (c.map gate) (bar v) = bar (run c v) := by
  induction c generalizing v with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,run,run,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,
      act_bar,ih]

theorem clean_bar (v : Space n) : clean n a (bar v) = bar (clean n a v) := by
  apply (split (finSumFinEquiv : Model.Layout (n+a) n a)).injective
  apply PiLp.ext
  intro r
  rw [split_bar,clean_block,clean_block]
  split
  · rfl
  · exact bar_zero.symm

theorem conjugated {X : Type} {u v : X → Space n} {δ : ℝ} (h : TwoWay u v B δ) :
    TwoWay (fun x => bar (u x)) (fun x => bar (v x)) B δ := by
  obtain ⟨a,ha,c,hc,_,he⟩ := h
  refine both (Close.of_circuit (c.map gate) ha (by rw [List.length_map]; exact hc) ?_)
  intro x
  rw [clean_bar,clean_bar,run_bar,← bar_sub,bar_norm]
  exact (he x).1

end FourierSchur.QuerySegmentsConjugate

end
end

-- Row Recursion Price Bills
section

/-! Equations (6.1), (7.1) and (5.4) for the actual slot occurrences in a
row extension. Retain the Billed witness of each circuit. In particular the
maximum tensor dimension is bounded with denominator D, not the smaller
alphabet size at the call site. No implementation of 7.1 is assumed in the
unconditional bound on any list of compiled slot circuits. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.RowRecursionPrice
open Model QueryPhysical
variable {L M u s w H p D G R : ℕ} {δ : ℝ} {lib : QueryPhysical.Library}

/-- The same local circuit witnesses the price and the norm bound, with the
gate count for tensor powers split off from the remaining elementary gates. -/
structure Ticket (lib : QueryPhysical.Library) (p D G : ℕ) (δ : ℝ) where
  key : ℕ × ℕ
  aux : ℕ
  code : Circuit (wiresCount p key.1 key.2 + aux)
  ordinary : ℕ
  calls : List ℕ
  aux_le : aux ≤ key.1 * G
  gate_le : ordinary ≤ key.1 * G
  mass_le : squares calls ≤ key.1 * G
  size_le : ∀ b ∈ calls, (b:ℝ) ≤ max 1 ((key.1:ℝ)/D)*G
  charges : Billed lib code ordinary calls
  correct : ∀ x y, idealStep p key.1 key.2 D x y →
    ‖run code (clean _ aux x) - clean _ aux y‖ ≤
      (δ + roundoff p key.1 key.2 D) * ‖x‖

theorem Ticket.inverse (a : Ticket lib p D G δ) (x y : Space (wiresCount p a.key.1 a.key.2))
    (h : idealStep p a.key.1 a.key.2 D x y) :
    ‖run (dagger a.code) (clean _ a.aux y) - clean _ a.aux x‖ ≤
      (δ + roundoff p a.key.1 a.key.2 D) * ‖x‖ := by
  rw [run_dagger,← (run a.code).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact a.correct x y h

/-- Extract the individual circuits at the actual §7 interface before
placement. Repeated slot requests result in repeated tickets. -/
theorem tickets (hc : Proposition71 lib p M s D G δ) (hd : 0 < D)
    {q : Slots} (hq : Suitable M s q) :
    ∃ l : List (Ticket lib p D G δ), l.map Ticket.key = q := by
  induction q with
  | nil => exact ⟨[],rfl⟩
  | cons a l ih =>
    obtain ⟨K,j⟩ := a
    obtain ⟨hk,hK,hj,hJ⟩ := hq K j List.mem_cons_self
    obtain ⟨a,ha,c,g,hg,t,ht,hb,hbilled,he⟩ :=
      real_times hd (hc K j hk hK hj hJ)
    obtain ⟨ts,hs⟩ := ih (fun k j h => hq k j (List.mem_cons_of_mem _ h))
    let b : Ticket lib p D G δ := ⟨(K,j),a,c,g,t,ha,hg,ht,hb,hbilled,he⟩
    exact ⟨b::ts,by rw [List.map_cons,hs]⟩

theorem accumulated (l : List (Ticket lib p D G δ)) :
    (l.map Ticket.ordinary).sum ≤ work (l.map Ticket.key)*G ∧
    squares (l.flatMap Ticket.calls) ≤ work (l.map Ticket.key)*G ∧
    (l.map Ticket.aux).sum ≤ work (l.map Ticket.key)*G := by
  induction l with
  | nil => simp [work,squares]
  | cons a l ih =>
    have he : work ((a::l).map Ticket.key) =
        a.key.1 + work (l.map Ticket.key) := by simp [work]
    rw [he,add_mul,List.flatMap_cons,squares_append,List.map_cons,List.sum_cons,
      List.map_cons,List.sum_cons]
    exact ⟨Nat.add_le_add a.gate_le ih.1,Nat.add_le_add a.mass_le ih.2.1,
      Nat.add_le_add a.aux_le ih.2.2⟩

theorem maximum (l : List (Ticket lib p D G δ))
    (hq : Suitable M s (l.map Ticket.key)) (b : ℕ) (hb : b ∈ l.flatMap Ticket.calls) :
    (b:ℝ) ≤ max 1 ((M:ℝ)/D)*G := by
  obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp hb
  have hk := (hq a.key.1 a.key.2 (List.mem_map.mpr ⟨a,ha,rfl⟩)).2.1
  refine (a.size_le b hb).trans ?_
  exact mul_le_mul_of_nonneg_right (max_le_max le_rfl
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity))) (by positivity)

theorem gate_total (hR : Priced lib R) (l : List (Ticket lib p D G δ)) :
    (l.map fun a => a.code.length).sum ≤
      (l.map Ticket.ordinary).sum + squares (l.flatMap Ticket.calls)*R := by
  induction l with
  | nil => simp [squares]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,squares_append,add_mul]
    have := priced hR a.charges
    omega

/-- Same external D for all four blocks. The sums exclude the separate
recursive encoder and the local reindexing operations outside the slots. -/
theorem eq_5_4 (h : Input L M u s w) {ts : List Table}
    (ht : List.Forall₂ (TableOK H) (changes L M u s w) ts)
    (l : List (Ticket lib p (s+w) G δ)) (hl : l.map Ticket.key = ledger (changes L M u s w) ts) :
    (l.map Ticket.ordinary).sum ≤ allowance M H*G ∧
    squares (l.flatMap Ticket.calls) ≤ allowance M H*G ∧
    (∀ b ∈ l.flatMap Ticket.calls, (b:ℝ) ≤ max 1 ((M:ℝ)/(s+w:ℕ))*G) ∧
    (l.map Ticket.aux).sum ≤ allowance M H*G ∧
    (∀ R, Priced lib R → (l.map fun a => a.code.length).sum ≤ allowance M H*G*(1+R)) := by
  obtain ⟨_,ha,hs,_⟩ := all_slots h ht
  rw [← hl] at ha hs
  have hz := Nat.mul_le_mul_right G ha
  obtain ⟨hc,hm,hw⟩ := accumulated l
  refine ⟨hc.trans hz,hm.trans hz,maximum l hs,hw.trans hz,?_⟩
  intro R hR
  rw [mul_add,mul_one]
  exact (gate_total hR l).trans (Nat.add_le_add (hc.trans hz)
    (Nat.mul_le_mul_right _ (hm.trans hz)))

end FourierSchur.RowRecursionPrice

end
end

-- Count Encoder
section

/-! E.2. The occupation encoder on all superpositions of the promised
arrays. The low wires contain the Gaussian grid. The high wires
initially store occupation counts and are cleared at the output. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.CountEncoder
open Model Control BitCircuit GridFlagAux
open ExactThree (ket zeroBits)
open OccupationPreparation LinearOccupationParallel LinearOccupationSort
open LinearOccupationArray (N B)
open CountBudget (slope)

variable {m κ : ℕ} {ε : ℝ}

/-- Explicit polynomial in the binary grid precision. -/
def fee (κ : ℕ) :=
  LinearOccupationArray.fee κ + CountReadout.scratch κ + CountReadout.cost κ (κ+1)

open LinearOccupationRetained (Growth var_growth const_growth add_growth mul_growth pow_growth)

theorem fee_growth : Growth fee 22 := by
  have hq := mul_growth (const_growth 2) var_growth
  have hw := add_growth hq hq
  have hs := add_growth hw hw
  have ht := add_growth (add_growth (add_growth hq (const_growth 1)) hq) (const_growth 1)
  have hn : Growth (fun κ => CountReadout.nodes (2*κ)) 3 :=
    add_growth (const_growth 2) (mul_growth (const_growth 57)
      (mul_growth (const_growth CountReadout.cubic.choose) (pow_growth ht 3)))
  have ha : Growth CountReadout.scratch 3 :=
    add_growth hw (add_growth hs (mul_growth (const_growth 32) hn))
  have hd := mul_growth (const_growth 122)
    (add_growth (add_growth var_growth (const_growth 0)) (const_growth 3))
  have ho : Growth (fun κ => GaussianPreparation.occupationCost κ 0) 17 :=
    mul_growth (add_growth hw (const_growth 1))
      (pow_growth (mul_growth (const_growth 4) (add_growth (mul_growth (const_growth 3)
        (pow_growth (add_growth hd (const_growth 1)) 2)) (const_growth 2))) 8)
  have hr : Growth CountReadout.rotationCost 17 :=
    add_growth (mul_growth (const_growth 2) (add_growth ho (const_growth 2)))
      (add_growth (mul_growth (const_growth 384) hn) (mul_growth (const_growth 4) hs))
  have hb := add_growth var_growth (const_growth 1)
  have hc : Growth (fun κ => CountReadout.cost κ (κ+1)) 18 :=
    add_growth (mul_growth hb (mul_growth (const_growth 22) hr))
      (mul_growth (const_growth 2) (add_growth (pow_growth hb 2) hb))
  exact add_growth (add_growth LinearOccupationArray.fee_growth ha) hc

theorem size (hκ : 2 ≤ κ) (fit : Fits κ (2^bits m)) :
    CountArray.charge m κ (bits m) ≤ m*CountReadout.cost κ (κ+1) := by
  have hb := (scale_bound κ (bits m) hκ fit).2
  unfold CountArray.charge CountReadout.cost
  gcongr

theorem encode (hm : 0 < m) (hκ : 2 ≤ κ) (hε : ε ≤ 1)
    (hs : CountBudget.budget κ (2^bits m) ≤ ε) (S : Finset (Labels m))
    (hv : ∀ x ∈ S, valid x) :
    ∃ t, t ≤ m*fee κ ∧ ∃ H : Circuit (N m κ+t+B m), H.length ≤ m*fee κ ∧
      (dagger H).length ≤ m*fee κ ∧ ∀ α : Labels m → ℂ,
      ‖run H (∑ x ∈ S, α x • branch (code x) (ket (zeroBits (N m κ+t)))) -
        branch (zeroBits (B m)) (clean (N m κ) t (∑ x ∈ S, α x • CountArray.output κ x))‖ ≤
          ε * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by
  obtain ⟨fit,h₀⟩ := CountBudget.small_binary (b:=bits m) hκ (hs.trans hε)
  have he := CountRates.erase hκ m
  have hp : error m κ ≤ CountBudget.budget κ (2^bits m)/2 := CountRates.prepare m κ
  have hsmall : CountArray.error m κ (bits m) ≤ 1 := by linarith
  obtain ⟨D,hD,h⟩ := CountArray.erase hκ h₀ hsmall S
  obtain ⟨t,ht,G,hG,hg⟩ := LinearOccupationArray.prepare_pos hm hκ fit S hv
  obtain ⟨H,hH,hf⟩ := CountAssembly.compose (n:=N m κ) (b:=B m)
    (r:=CountArray.ancilla m κ) (t:=t) S code (CountArray.output κ) G D _ _ hg h
  have hu := LinearOccupationArray.cost_le_pos hm hκ fit
  have hs' := size hκ fit
  have ha : CountArray.ancilla m κ = m*CountReadout.scratch κ := by simp [CountArray.ancilla]
  have hf' : m*fee κ =
      m*LinearOccupationArray.fee κ + m*CountReadout.scratch κ + m*CountReadout.cost κ (κ+1) :=
    by unfold fee; ring
  have hc : H.length ≤ m*fee κ := by omega
  refine ⟨t+CountArray.ancilla m κ,by omega,H,hc,(dagger_cost H).trans_le hc,?_⟩
  intro α
  exact (hf α).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

theorem physical (hm : 1 < m) (hκ : 2 ≤ κ) {A c L : ℝ} (hA : 0 ≤ A) (hL : 1 ≤ L)
    (h : (m:ℝ) ≤ Real.exp (2*c*L)) (hk : slope A c * L ≤ (κ:ℝ))
    (S : Finset (Labels m)) (hv : ∀ x ∈ S, valid x) :
    ∃ t, t ≤ m*fee κ ∧ ∃ H : Circuit (N m κ+t+B m), H.length ≤ m*fee κ ∧
      (dagger H).length ≤ m*fee κ ∧ ∀ α : Labels m → ℂ,
      ‖run H (∑ x ∈ S, α x • branch (code x) (ket (zeroBits (N m κ+t)))) -
        branch (zeroBits (B m)) (clean (N m κ) t (∑ x ∈ S, α x • CountArray.output κ x))‖ ≤
          Real.exp (-A*L) * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by
  exact encode (by omega) hκ (Real.exp_le_one_iff.mpr (by nlinarith))
    (CountRates.exponential (by omega) hL h hk) S hv

end FourierSchur.CountEncoder

end
end

-- Shear End Aggregate
section

/-! # E.3, identifying the actual encoder with the finite cell averages

The tensor of single-coordinate averages agrees with the cell average
on all signals, including the zero occupations of the second array.
All equalities are on the actual binary Hilbert spaces.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.ShearEndAggregate

open Model Control BitCircuit GridFlagAux MeasureTheory Finset
open ShearGatesWords (Block)
open ShearGatesNumbers ShearGatesReference ShearGatesPhysical ShearGatesFactors
open ShearEndWires ShearEndLayout FiniteShears
open ExactThree (zeroBits ket)
open LinearOccupationArray (N B)

variable {n p q κ t : ℕ}

theorem controls_bijective (n p : ℕ) :
    Function.Bijective (code : Block n p → Bits (controlWidth n p)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨Encoding.inj, ?_⟩
    rw [card_block]
    exact (show Fintype.card (Bits (controlWidth n p)) = 2^controlWidth n p by
      simp [Bits]).symm

def controls (n p : ℕ) : Block n p ≃ Bits (controlWidth n p) :=
  Equiv.ofBijective code (controls_bijective n p)

theorem present_onto (n q : ℕ) :
    Function.Surjective (present (n:=n) (q:=q)) := by
  intro i
  let j := i ∘ (route n q).symm
  obtain ⟨u,v,h⟩ := pack_surj (flat (controlWidth n q) (controlWidth n q)) j
  obtain ⟨x,hx⟩ := (controls n q).surjective v
  obtain ⟨y,hy⟩ := (controls n q).surjective u
  change code x = v at hx
  change code y = u at hy
  refine ⟨(x,y), ?_⟩
  rw [present, code_pack x y, hx,hy,← h]
  exact funext fun s => by simp [j]

abbrev SumWidth (n κ t : ℕ) := N (modes n) κ + t + B (modes n)

def start (κ t : ℕ) (s : Finset (Levels n)) (x : Levels n → ℂ) : Space (SumWidth n κ t) :=
  ∑ u ∈ s, x u • branch (code (ShearEndWires.label u)) (ket (zeroBits (N (modes n) κ + t)))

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
    (x : Block n p → Levels n → ℂ) : Space (size n p q) :=
  vector (q:=q) (fun h j => μ h * ShearCells.amplitude j (input s (x h)))

theorem index_identify (h : Block n p) (z : Plane n q) :
    ShearGatesReference.index n p q (h, identify n q z) = code (h,z) := by
  change code (h,(identify n q).symm (identify n q z)) = _
  rw [Equiv.symm_apply_apply]

theorem match_cells (hn : 1 ≤ n) (s : Finset (Levels n))
    (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2) (μ : Block n p → ℂ) (x : Block n p → Levels n → ℂ)
    (h : Block n p) :
    split (flat (N (modes n) κ) (controlWidth n p))
      (rearrange (arrange n p (2*κ)) (atCell (2*κ) s μ x)) (code h) =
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
    split (flat (SumWidth n κ t) (controlWidth n p)) (register κ t s μ x) (code h) =
      μ h • start κ t s (x h) := by
  rw [register, LinearIsometryEquiv.apply_symm_apply]
  change μ ((controls n p).symm (controls n p h)) •
    start κ t s (x ((controls n p).symm (controls n p h))) = _
  rw [Equiv.symm_apply_apply]

end FourierSchur.ShearEndAggregate

end
end

-- Tensor Rows Clean
section

/-! Section 8. Eliminating the length register as well. The occupation
array contains the exact integral length at the final prefix endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.TensorRows
open Finset LabelConversion BitCircuit RoutingCircuit NandCompiler
open LinearOccupationParallel (Labels)
variable {X : Type} {l a : ℕ}

theorem final_cut (y : Source l a) : cut (address y) (a*a) = y.1.val := by
  let s := univ.filter (fun i : Fin l => i.val < y.1.val)
  have e : univ.filter (fun i => (address y i).val < a*a) = s := by
    ext i
    unfold s
    rw [mem_filter,mem_filter,address]
    split
    next hi => simp [hi]
    next hi => simp [hi]
  rw [cut,e]
  apply Eq.trans (b:= (univ : Finset (Fin y.1.val)).card)
  · exact Finset.card_bij' (fun i hi => (⟨i.val,(mem_filter.mp hi).2⟩ : Fin y.1.val))
      (fun j _ => (⟨j.val,by have := j.isLt; omega⟩ : Fin l))
      (fun _ _ => mem_univ _) (fun j _ => mem_filter.mpr ⟨mem_univ _,j.isLt⟩)
      (fun _ _ => rfl) (fun _ _ => rfl)
  simp

theorem length_price (ha : 2 ≤ a) (hl : l ≤ a^2) :
    2+a*a*(6*bits (a*a)+2) + trimPrice (l+1) ≤ budget a := by
  rw [sq] at hl
  have hm : 0 < a*a := by positivity
  have hd : digits (l+1) ≤ D (a*a) := by
    apply Nat.clog_le_of_le_pow
    rw [D,pow_succ]
    have := LabelConversion.fits (a*a)
    omega
  have hu : trimPrice (l+1) ≤ 14*D (a*a)^6 := by
    unfold trimPrice
    linarith only [hd,scalar (a*a),Nat.mul_self_le_mul_self hd,power (a*a) (i:=2) (by decide)]
  have h₁ := Nat.mul_le_mul_left (a*a) ((bits_le (a*a)).trans (scalar (a*a)))
  have h₂ : a*a ≤ a*a * D (a*a)^6 := Nat.le_mul_of_pos_right _ (by unfold D; positivity)
  have h₃ := Nat.le_mul_of_pos_left (D (a*a)^6) hm
  change _ ≤ 1000000000000*(a*a)*D (a*a)^6
  linarith only [hu,h₁,h₂,h₃,hm]

theorem length_from (ha : 2 ≤ a) (hl : l ≤ a^2) :
    From (counts (l:=l) (a:=a)) (fun y => y.1) (budget a) := by
  have h := length_price ha hl
  rcases l with _|l
  · have he : (fun y : Source 0 a => y.1) = fun _ => (0 : Fin 1) :=
      by funext y; apply Fin.ext; omega
    rw [he]
    exact (fixed _ _).weaken (by omega)
  rw [sq] at hl
  let x := fun y : Source (l+1) a => address y
  let w := bits (a*a)
  have hs := (unpack (l:=l+1) (a:=a)).trans ((scan_circuit (l+1) (a*a) w).restrict x)
  have he := hs.get (Fin.last (a*a))
  simp only [x,starts,Fin.val_last,final_cut,Nat.zero_add] at he
  have hw : (l+1)+1 ≤ 2^w := Nat.succ_le_of_lt (hl.trans_lt (fits _ (by positivity)))
  have hg : From (fun y : Source (l+1) a => num w y.1.val) (fun y => y.1)
      (trimPrice (l+1+1)) := trim_word (by omega) hw (From.self _)
  exact (he.trans hg).weaken h

theorem encode_flat (ha : 2 ≤ a) (hl : l ≤ a^2)
    (y : X → Source l a) (hy : ∀ x, Valid (y x)) :
    From y (fun x => flat (counts (y x))) (budget a) :=
  ((encode ha hl y hy).snd.trans ((flat_from a).restrict (fun x => counts (y x)))).weaken
    (by omega)

theorem decode_flat (ha : 2 ≤ a) (hl : l ≤ a^2)
    (y : X → Source l a) (hy : ∀ x, Valid (y x)) :
    From (fun x => flat (counts (y x))) y (2*budget a) := by
  have hg := (from_flat a).restrict (fun x => counts (y x))
  have hk := hg.trans ((length_from ha hl).restrict y)
  exact ((hk.pair hg).trans (decode ha hl y hy)).weaken (by omega)

theorem clean (ha : 2 ≤ a) (hl : l ≤ a^2)
    (y : X → Source l a) (hy : ∀ x, Valid (y x)) :
    Reach (fun x => ket (code (y x))) (fun x => ket (code (flat (counts (y x)))))
      (600*budget a) := by
  refine (Reach.of_from (encode_flat ha hl y hy) (decode_flat ha hl y hy)).mono ?_
  have hw : width (Labels (a*a)) = width (Counts a) := by
    simp only [Labels,Counts,width_function,width_bitvec,Fintype.card_fin,Nat.mul_assoc]
    rfl
  have h := width_bound ha hl
  rw [width_product (Fin (l+1)) (Counts a)] at h
  rw [hw]
  omega

theorem coherent (ha : 2 ≤ a) (hl : l ≤ a^2)
    (J : X → Type) [∀ x, Fintype (J x)] (y : ∀ x, J x → Source l a)
    (hy : ∀ x i, Valid (y x i)) (z : ∀ x, J x → ℂ) :
    Reach (fun x => ∑ i, z x i • ket (code (y x i)))
      (fun x => ∑ i, z x i • ket (code (flat (counts (y x i))))) (600*budget a) :=
  (clean ha hl (fun p : Σ x, J x => y p.1 p.2) (fun p => hy p.1 p.2)).sum z

theorem flat_injective (ha : 2 ≤ a) (hl : l ≤ a^2)
    {y z : Source l a} (hy : Valid y) (hz : Valid z)
    (h : flat (counts y) = flat (counts z)) : y = z := by
  obtain ⟨f,_,e⟩ := decode_flat ha hl (fun u : {y : Source l a // Valid y} => u.val)
    (fun u => u.property)
  exact (e ⟨y,hy⟩).symm.trans ((congrArg f h).trans (e ⟨z,hz⟩))

end FourierSchur.TensorRows

end
end

-- Tensor Call Four
section

/-! # Lemma 3.3. Four shared Schur calls with one coherent matrix register -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.TensorCall
open Model SchurFront
open scoped Classical

variable {l a t : ℕ} [NeZero l] [NeZero a] {I : Type} [Fintype I]
  {P : I → Mat a → Prop} {B C δ ε : ℝ}

/-- The two Schur calls on the incoming states are reversed, with the
same wires and gates, on the outgoing states. Neither the number of
controls nor the number of tableau blocks enters the error bound. -/
theorem four_calls (ha : 2 ≤ a) (p : I → Bits t) (hp : Function.Injective p) (hδ : 0 ≤ δ)
    (h : RoutedBoth (variableSource ha) (@tableauState l a _ _) B δ)
    (mid : Routed
      (fun w : Data l a I P => controlled p (encoded ha ∘ w.src) w.weight)
      (fun w => controlled p (encoded ha ∘ w.dst) w.weight) C ε) :
    RoutedBoth
      (fun w : Data l a I P => controlled p (variableSource ha ∘ w.src) w.weight)
      (fun w => controlled p (variableSource ha ∘ w.dst) w.weight)
      (4*B+2*(exchange l a : ℝ)+C) (4*δ+ε) := by
  obtain ⟨N,hx,hy,c,hc,he⟩ := controlled_circuit p hp _ _ (by positivity)
    (encode l a ha hδ h)
  rw [show 4*B+2*(exchange l a : ℝ)+C = 2*(2*B+(exchange l a : ℝ))+C by ring,
    show 4*δ+ε = 2*(2*δ)+ε by ring]
  exact sandwich c hx hy _ _ _ _ hc (fun w => he w.src w.weight w.norm)
    (fun w => he w.dst w.weight w.norm) mid

end FourierSchur.TensorCall

end
end

-- Tensor Call Small
section

/-! # Lemma 3.3. Capacity one, including the vacuum branch -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.TensorCall
open Model GateBounds BitCircuit NandCompiler RoutingCircuit
open Tableaux (Shape SYT Word)
open SchurFront (variableSource VariableInput variableWord zeroWord)
open LabelConversion (Packed)
open scoped Classical

variable {a k : ℕ}

theorem tiny_card (hk : k ≤ 1) :
    (Finset.univ : Finset (Fin k × Fin k)).card = k := by
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
  interval_cases k <;> rfl

def tinyShape (k : Fin 2) : Shape k.val :=
  ⟨Finset.univ,tiny_card (by omega),fun _ _ _ _ => Finset.mem_univ _⟩

theorem tiny_unique (hk : k ≤ 1) (s t : Shape k) : s = t := by
  have he (u : Shape k) : u.val = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [tiny_card hk,u.property.1])
  exact Subtype.ext ((he s).trans (he t).symm)

theorem tiny_syt (hk : k ≤ 1) {s : Shape k} (P Q : SYT s) : P = Q :=
  Subtype.ext (Equiv.ext fun _ => Fin.ext (by omega))

theorem tiny_block (x : VariableInput 1 a) (r : Key 1) : block x r = x.val r.1 := by
  rcases r with ⟨j,s,P⟩
  have hj : j.val ≤ 1 := by omega
  apply (SlotBlocks.S j.val a).injective
  funext z
  rcases z with ⟨t,H,Q⟩
  obtain rfl := tiny_unique hj s t
  rw [block,Bypass.retained,if_pos (tiny_syt hj _ _),tiny_syt hj P Q]

def tiny (k : Fin 2) : Header 1 := header ⟨k,tinyShape k,Bypass.rowTableau _⟩

theorem tiny_state (ha : 2 ≤ a) (x : VariableInput 1 a) :
    encoded ha x = ∑ k, ∑ y, x.val k y • ket (join (code (tiny k)) (variableWord ha k y)) := by
  rw [encoded,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : k.val ≤ 1 := by omega
  rw [Fintype.sum_sigma,Finset.sum_eq_single (tinyShape k)]
  · rw [Finset.sum_eq_single (Bypass.rowTableau (tinyShape k))]
    · simp only [tiny_block]
      rfl
    · intro P _ hP
      exact False.elim (hP (tiny_syt hk _ _))
    · simp
  · intro s _ hs
    exact False.elim (hs (tiny_unique hk _ _))
  · simp

abbrev Tiny (a : ℕ) := Fin 2 × Word 1 a

def tinySave (x : Tiny a) := (tiny x.1,x)

theorem tiny_cost (a : ℕ) : From (fun x : Tiny a => x) tinySave 0 := by
  have e : From (fun x : Tiny a => x) (fun x => (tiny x.1).2) 0 := by
    refine ⟨_, HasCost.rewire (f := fun x : Tiny a => (tiny x.1).2) (fun i => Fin.elim0 i) ?_,
      fun _ => rfl⟩
    intro x
    funext i
    exact Fin.elim0 i
  have h := From.self (fun x : Tiny a => x)
  exact (h.fst.pair e).pair h

theorem tiny_wire (a : ℕ) :
    Reach (fun x : Tiny a => ket (code x))
      (fun x => ket (code (tinySave x))) (exchange 1 a) := by
  have back : From (@tinySave a) (fun x => x) 0 := (From.self _).snd
  apply (Reach.of_from (tiny_cost a) back).mono
  simp only [Tiny,Header,Word,width_product,LabelConversion.packed_width,width_function,
    Fintype.card_fin]
  change 192*(0+0)+3*((1+1*bits a)+(1+(0+0)+(1+1*bits a))) ≤ 100*1*(1+bits a)
  omega

theorem tiny_encode (ha : 2 ≤ a) :
    Reach (variableSource ha) (encoded (l:=1) ha) (exchange 1 a) := by
  obtain ⟨N,hx,hy,hn,hm,c,hc,he⟩ := tiny_wire a
  have hp (k : Fin 2) (y : Word k.val a) :
      run c (ReachPad hx (ket (variableWord ha k y))) =
        ReachPad hy (ket (join (code (tiny k)) (variableWord ha k y))) := by
    have h := he (k,zeroWord ha k y)
    simp only [tinySave,GridFlagAux.code_pair] at h
    exact h
  refine ⟨N,hx,hy,hn,hm,c,hc,fun x => ?_⟩
  simp only [variableSource,tiny_state,map_sum,map_smul,hp]

end FourierSchur.TensorCall

end
end

-- Refine Input Cost
section

/-! Algorithm 4.2. Gate count linear in the alphabet word length.
Only the payload and the alphabet-key comparison charge that length. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RefineInput
open BitCircuit ElementarySize
open GateBounds (bits)

variable {n d h L b : ℕ}

def base (L : ℕ) := (6*L+7)*100000000*(5*L+1)^5 + 2*(32*L+31) + 2*oneTick L + 4

theorem tick_poly : IsPolynomial oneTick := by
  have w := index.add (const 2)
  have p := w.add (const 1)
  have a := (const 8).mul (p.pow 2)
  have u := w.mul (const 2)
  exact ((((const 2).add u).add a).add u).add
    (((const 2).add ((const 16).mul (p.pow 3))).add a)

theorem base_poly : IsPolynomial base := by
  have x := (((const 6).mul index).add (const 7)).mul (const 100000000)
  have y := (((const 5).mul index).add (const 1)).pow 5
  have z := (const 2).mul (((const 32).mul index).add (const 31))
  exact (((x.mul y).add z).add ((const 2).mul tick_poly)).add (const 4)

theorem cost_poly : IsPolynomial (fun L => 5*base L) := (const 5).mul base_poly

def cost : Polynomial ℕ := cost_poly.choose

def cap (n d L : ℕ) := n*Nat.clog 2 d*base L

theorem cost_eq (n d L : ℕ) : n*Nat.clog 2 d*cost.eval L = 5*cap n d L := by
  rw [cost,cost_poly.choose_spec,cap]
  ring

theorem cap_low (hn : 2 ≤ n) (hd : 2 ≤ d) (L : ℕ) : 4 ≤ cap n d L := by
  have hm : 1 ≤ n*Nat.clog 2 d :=
    Nat.mul_pos (by omega) (Nat.clog_pos (by decide) hd)
  exact le_trans (show 4 ≤ base L by unfold base; omega) (Nat.le_mul_of_pos_left _ hm)

theorem cap_ticks (hd : 2 ≤ d) (n L : ℕ) : n*(2*oneTick L) ≤ cap n d L := by
  rw [cap,mul_assoc]
  exact Nat.mul_le_mul_left _ (le_trans (show 2*oneTick L ≤ base L by unfold base; omega)
    (Nat.le_mul_of_pos_left _ (Nat.clog_pos (by decide) hd)))

theorem cap_flags (hd : 2 ≤ d) (n : ℕ) (hh : h ≤ 4*L) :
    n*(2*flagCost d h) ≤ cap n d L := by
  have h₁ : 1 ≤ Nat.clog 2 d := Nat.clog_pos (by decide) hd
  have h₂ := Nat.le_mul_of_pos_left L h₁
  rw [cap,mul_assoc,flagCost,Nat.clog_pow 2 h (by decide)]
  apply Nat.mul_le_mul_left
  refine le_trans ?_ (Nat.mul_le_mul_left (Nat.clog 2 d)
    (show 2*(32*L+31) ≤ base L by unfold base; omega))
  linarith

theorem cap_sort (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) (hh : h ≤ 4*L)
    (hb : b ≤ Nat.clog 2 d + 6*L+4) : RefineSort.cost n d h b ≤ cap n d L := by
  have h₁ : 1 ≤ Nat.clog 2 d := Nat.clog_pos (by decide) hd
  have h₂ := Nat.le_mul_of_pos_left L h₁
  have hv : Nat.clog 2 n ≤ L := Nat.clog_le_of_le_pow (by omega)
  rw [RefineSort.cost,bits,bits,cap]
  calc
    _ ≤ n*(Nat.clog 2 d*(6*L+7))*100000000*(5*L+1)^5 := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by linarith)))
        (Nat.pow_le_pow_left (by omega) _)
    _ = n*Nat.clog 2 d*((6*L+7)*100000000*(5*L+1)^5) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by unfold base; omega)

theorem record_width (hh : h ≤ 4*L) (d : ℕ) :
    width (Record d h L) ≤ Nat.clog 2 d + 6*L+4 := by
  rw [width_product,width_product,width_function,Fintype.card_bool]
  change Nat.clog 2 d + Nat.clog 2 (2^h) + 2*(L+2) ≤ _
  rw [Nat.clog_pow 2 h (by decide)]
  omega

end FourierSchur.RefineInput

end
end

-- C Build Blocks Cost
section

/-! # C.4. Boolean gate count for the three signed blocks at one site -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.CBuildBlocks
open CBuildBase CBuildFixed BitCircuit
open CBuildLists (Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open ElementaryFixed (cost ofNatWord sub_cost)

variable {L : ℕ}

def entryBill (L : ℕ) : ℕ :=
  4 + CBuildValues.budget.eval L + cost (p L) + cost (p L) + (2*p L+4)*3

theorem static_cost (L : ℕ) (v : Scalar L) :
    HasCost (fun _ : Context L => v) (entryBill L) :=
  (HasCost.const _ v).mono (by unfold entryBill; omega)

theorem negative_cost {f : Context L → Scalar L}
    (hf : HasCost f (CBuildValues.budget.eval L)) :
    HasCost (fun x => 0 - f x) (entryBill L) :=
  ((sub_cost (p L)).comp ((HasCost.const _ (0 : Scalar L)).pair hf)).mono
    (by unfold entryBill; omega)

theorem negative_power_cost (L : ℕ) (b : Bool) (a : Deg L) :
    HasCost (fun x : Context L => 0 - ofNatWord (p L) ((x b).1.1.2 a)) (entryBill L) := by
  have hz := (HasCost.fst (SiteInfo L) (SlotState L)).comp (CBuildValues.context_cost L b)
  have hw := ((HasCost.snd (Tick L) (Powers L)).comp hz).get a
  have hf := (CBuildPower.natural_cost (p L) (500*L^2+2)).comp hw
  exact ((sub_cost (p L)).comp ((HasCost.const _ (0 : Scalar L)).pair hf)).mono
    (by unfold entryBill; omega)

theorem edge_cost (L : ℕ) (b : Bool) (t s : Code L) :
    HasCost (fun x : Context L => if (x b).2 t s then 0 - one L else 0) (entryBill L) := by
  have hm := (HasCost.snd (SiteInfo L × SlotState L) (Code L → Code L → Bool)).comp
    ((HasCost.id (Context L)).get b)
  have hz := HasCost.const (Context L) (0 : Scalar L)
  have hn := HasCost.const (Context L) (0 - one L)
  have h := (RoutingCircuit.select (Scalar L)).comp (((hm.get t).get s).pair (hn.pair hz))
  have hw : width (Scalar L) = 2*p L+4 := rfl
  rw [hw] at h
  exact h.mono (by unfold entryBill; omega)

theorem home_cost (L : ℕ) (h : Option Bool) (i j : Lane L) :
    HasCost (fun x => home L h x i j) (entryBill L) := by
  rcases i with (_|c|⟨b,s,a⟩) <;> rcases j with (_|d|⟨e,t,g⟩) <;> simp only [home]
  · exact static_cost L _
  · exact static_cost L _
  · exact static_cost L _
  · exact negative_cost (CBuildValues.base_cost L c)
  · exact static_cost L _
  · exact negative_cost (CBuildValues.coeff_cost L c e t g)
  · by_cases hs : s = none
    · simp only [if_pos hs]
      exact negative_power_cost L b a
    · simp only [if_neg hs]
      exact static_cost L _
  · exact static_cost L _
  · exact static_cost L _

theorem next_cost (L : ℕ) (d : Bool) (i j : Lane L) :
    HasCost (fun x => nextTo L d x i j) (entryBill L) := by
  rcases i with (_|_|⟨b,s,a⟩) <;> rcases j with (_|_|⟨c,t,g⟩) <;> simp only [nextTo]
  all_goals try exact static_cost L _
  by_cases h : b = c ∧ a = g ∧ c = d
  · simp only [if_pos h]
    exact edge_cost L c t s
  · simp only [if_neg h]
    exact static_cost L _

theorem entry_cost (L : ℕ) (h : Option Bool) (k : Fin 3) (i j : Lane L) :
    HasCost (fun x => blocks L h x k i j) (entryBill L) := by
  by_cases hk : k = 0
  · simp only [blocks,if_pos hk]
    exact next_cost L true i j
  by_cases hl : k = 1
  · simp only [blocks,if_neg hk,if_pos hl]
    exact home_cost L h i j
  simp only [blocks,if_neg hk,if_neg hl]
  exact next_cost L false i j

theorem row_cost (L : ℕ) (h : Option Bool) (k : Fin 3) (i : Lane L) :
    HasCost (fun x => blocks L h x k i) (Fintype.card (Lane L)*entryBill L) :=
  HasCost.tabulate (f := fun j x => blocks L h x k i j) (entry_cost L h k i)

theorem block_cost (L : ℕ) (h : Option Bool) (k : Fin 3) :
    HasCost (fun x => blocks L h x k)
      (Fintype.card (Lane L)*(Fintype.card (Lane L)*entryBill L)) :=
  HasCost.tabulate (f := fun i x => blocks L h x k i) (row_cost L h k)

theorem lane_card (L : ℕ) :
    Fintype.card (Lane L) = 1+(2+2*(((L+1)*3+1)*(100*L+1))) := by
  have hc : Fintype.card (Code L) = (L+1)*3+1 := by simp [Code]
  have hd : Fintype.card (Deg L) = 100*L+1 := Fintype.card_fin _
  have ht := (Fintype.card_prod (Code L) (Deg L)).trans (congrArg₂ Nat.mul hc hd)
  have hp := (Fintype.card_prod Bool (Code L × Deg L)).trans
    (congrArg₂ Nat.mul Fintype.card_bool ht)
  have hs : Fintype.card (Bool ⊕ (Bool × Code L × Deg L)) =
      2+2*(((L+1)*3+1)*(100*L+1)) :=
    Fintype.card_sum.trans (congrArg₂ Nat.add Fintype.card_bool hp)
  exact Fintype.card_sum.trans (congrArg₂ Nat.add Fintype.card_unit hs)

open Polynomial

def budget : Polynomial ℕ :=
  let r : Polynomial ℕ := 5000*X^2
  let c := 100000*(r+1)^4
  let e := 4 + CBuildValues.budget + c + c + (2*r+4)*3
  let n : Polynomial ℕ := 1+(2+2*(((X+1)*3+1)*(100*X+1)))
  3*(n*(n*e))

theorem budget_eval (L : ℕ) :
    budget.eval L = 3*(Fintype.card (Lane L)*(Fintype.card (Lane L)*entryBill L)) := by
  rw [lane_card]
  simp [budget,entryBill,cost,p]

theorem blocks_cost (L : ℕ) (h : Option Bool) : HasCost (blocks L h) (budget.eval L) := by
  have hb := HasCost.tabulate (f := fun k x => blocks L h x k) (block_cost L h)
  rw [Fintype.card_fin] at hb
  rw [budget_eval]
  exact hb

end FourierSchur.CBuildBlocks

end
end

-- C Build Lists Valid
section

/-! Each link is controlled by the flag of its target. Both traversals restart
at every list boundary even though they are shared across the entire array. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildLists
open COneLaw CBuildBase CFourKernel CFourSlots CFourCoeff CBuildScan
variable {m n L : ℕ}

abbrev Half (L : ℕ) := (SiteInfo L × SlotState L) × (Code L → Code L → Bool)
abbrev Bundle (m L : ℕ) := CBuildScan.Chain m L × (Fin m → SlotState L)

def chain (m L : ℕ) (b : Bool) (x : RawInput m L) : CBuildScan.Chain m L :=
  fun i => (CBuildPower.site L ((x i).1 b),(x i).2 b)

def snapshot (m L : ℕ) (b : Bool) (x : CBuildScan.Chain m L) : Bundle m L :=
  (x,CBuildScan.all m L b x)

def record (m L : ℕ) (b : Bool) (i : Fin m) (z : Bundle m L) : Half L :=
  (((z.1 i).1,z.2 i),if (z.1 i).2 then route L (z.2 (previous b i),(z.1 i).1)
    else fun _ _ => false)

def directional (m L : ℕ) (b : Bool) (x : RawInput m L) (i : Fin m) : Half L :=
  record m L b i (snapshot m L b (chain m L b x))

def contexts (m L : ℕ) (x : RawInput m L) (i : Fin m) : Context L :=
  fun b => directional m L b x i

variable (s : Lists m n) (hN : 32*n ≤ 2^L) (k : Fin s.count)

theorem flag (L : ℕ) (i : Fin (s.len k)) (b : Bool) :
    (chain m L b (encoded s L) (s.ix ⟨k,i⟩)).2 = decide (0 < rank b i) :=
  encoded_flag s L k i b

theorem state_good (b : Bool) (i : Fin (s.len k)) :
    Good (sites s hN k) b i (CBuildScan.all m L b (chain m L b (encoded s L)) (s.ix ⟨k,i⟩)) := by
  induction h : rank b i generalizing i with
  | zero =>
    rw [all_first b _ _ (by rw [flag,h]; rfl)]
    exact first_good _ h (encoded_tick s hN k i b) (encoded_powers s hN k i b)
  | succ a ih =>
    obtain ⟨u,hu⟩ := rank_prev b i (by omega)
    rw [all_step b _ _ _ (by rw [flag]; exact decide_eq_true (by omega)) (link s k b hu)]
    exact step_good _ (ih u (by omega)) hu (encoded_tick s hN k i b)
      (encoded_powers s hN k i b)

theorem valid (i : Fin (s.len k)) :
    Valid (sites s hN k) i (contexts m L (encoded s L) (s.ix ⟨k,i⟩)) := by
  intro b
  refine ⟨encoded_tick s hN k i b,encoded_powers s hN k i b,state_good s hN k b i,?_,?_⟩
  · intro j hij t r
    simp only [contexts,directional,record,snapshot,flag,decide_eq_true (show 0 < rank b i by omega),
      if_true,previous_of (link s k b hij)]
    exact route_good _ (state_good s hN k b j) (i := i) (by omega) (encoded_tick s hN k i b) t r
  · intro h t r
    simp [contexts,directional,record,snapshot,flag,h]

end FourierSchur.CBuildLists

end
end

-- Small Prepare Plan
section

/-! A.7. A coherent score table is retained as the base of the binary
tree. Decisions at depth i use only the strictly earlier address bits. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.SmallPrepare
open Model BitCircuit Finset RoutingCircuit COneFlow
open scoped Classical
variable {N L : ℕ}

def seen (z : Addr N) (n : ℕ) : Addr N :=
  fun t => if t.val < n then z t else false

theorem test_before (z y : Addr N) (i : Fin (digits N)) (b : Bool) :
    test (seen z i.val) i b y ↔ test z i b y := by
  unfold test
  apply and_congr_left'
  exact forall_congr' (fun t => forall_congr' fun ht => by
    rw [seen,if_pos (show t.val < i.val from ht)])

theorem reading_before (x : Scores N L) (z : Addr N) (i : Fin (digits N)) :
    reading x (seen z i.val) i = reading x z i := by
  have hs (b : Bool) : amount x (seen z i.val) i b = amount x z i b := by
    unfold amount
    refine sum_congr rfl fun j _ => ?_
    simp only [test_before]
  simp only [reading,word,hs]

theorem seen_init (N L : ℕ) : From (fun z : Scores N L × Addr N => z.1)
    (fun z => (z.1,seen z.2 0)) 2 := by
  have h := (HasCost.id (Scores N L)).pair (HasCost.const _ (NandCompiler.zeros (digits N)))
  refine ⟨_,h,fun z => Prod.ext rfl ?_⟩
  funext t
  simp [seen,NandCompiler.zeros]

theorem seen_next (N L : ℕ) (i : Fin (digits N)) :
    From (fun z : Scores N L × Addr N => (z.1,seen z.2 i.val,z.2 i))
      (fun z => seen z.2 (i.val+1)) (ratioPrice N L) := by
  apply From.weaken (s:=0) _ (Nat.zero_le _)
  apply From.wires
  intro j
  let a := fun z : Scores N L × Addr N => (z.1,seen z.2 i.val,z.2 i)
  by_cases h : j = i
  · subst j
    have e (z : Addr N) : seen z (i.val+1) i = z i := by simp [seen]
    simp only [e]
    exact (From.self a).snd.snd
  · have e (z : Addr N) : seen z (i.val+1) j = seen z i.val j := by
      simp only [seen,show j.val < i.val+1 ↔ j.val < i.val by omega]
    simp only [e]
    exact (From.self a).snd.fst.get j

def plan (N L : ℕ) :
    Plan (fun x : Scores N L => x) (m:=digits N) (L:=L) reading 2 (ratioPrice N L)
      (Scores N L) (Addr N) where
  base x := x
  state _ := seen
  init := seen_init N L
  current i := ⟨_,ratio_cost i,fun z => reading_before z.1 z.2 i⟩
  next := seen_next N L

end FourierSchur.SmallPrepare

end
end

-- Small Cycle
section

/-! A.7. The last-image coset cycle as an ordered chain of adjacent
transpositions. Each intermediate action is norm-preserving. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section
namespace FourierSchur.SmallFourier
open Tableaux YoungForm Finset
open scoped Classical
variable {k : ℕ}

theorem cycle_step (i : Fin k) :
    cycle i.castSucc = Equiv.swap i.castSucc i.succ * cycle i.succ := by
  apply Equiv.ext
  intro x
  rw [Equiv.Perm.mul_apply]
  cases x using Fin.lastCases with
  | last => rw [cycle_last, cycle_last, Equiv.swap_apply_right]
  | cast j =>
    rw [cycle_cast,cycle_cast]
    have h1 : i.castSucc.val = i.val := rfl
    have h2 : i.succ.val = i.val+1 := rfl
    have h3 : j.castSucc.val = j.val := rfl
    have h4 : j.succ.val = j.val+1 := rfl
    rcases lt_trichotomy j i with h|h|h
    · rw [Fin.succAbove_castSucc_of_lt _ _ h, Fin.succAbove_succ_of_le _ _ h.le,
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    · subst j
      rw [Fin.succAbove_castSucc_self, Fin.succAbove_succ_self, Equiv.swap_apply_left]
    · rw [Fin.succAbove_castSucc_of_le _ _ h.le, Fin.succAbove_succ_of_lt _ _ h,
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

theorem action_mul (r s : Perm k) (z : FourierLabel k → ℂ) :
    action (r*s) z = action r (action s z) := by
  funext L
  simp only [action,map_mul,Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,
    sum_mul,mul_assoc,mul_sum]
  exact sum_comm

theorem action_transform (r : Perm k) (z : Perm k → ℂ) :
    action r (transform z) = transform (fun g => z (r⁻¹*g)) := by
  funext L
  conv_rhs => rw [transform, ← Equiv.sum_comp (Equiv.mulLeft r)]
  simp only [Equiv.coe_mulLeft,inv_mul_cancel_left, action,transform,Tableaux.fourier,
    Matrix.of_apply,map_mul,Matrix.mul_apply,Complex.ofReal_mul,Complex.ofReal_sum,
    mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun g _ => sum_congr rfl fun T _ => by ring

theorem action_norm (r : Perm k) (z : FourierLabel k → ℂ) :
    ‖SmallYoung.input (action r z)‖ = ‖SmallYoung.input z‖ := by
  obtain ⟨x,rfl⟩ := transform_surjective k z
  rw [action_transform, SmallYoung.input_norm, SmallYoung.input_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq,transform_norm]
  exact Equiv.sum_comp (Equiv.mulLeft r⁻¹) (fun g => ‖x g‖^2)

def partialCycle (i d : Fin (k+1)) : Perm (k+1) := cycle (max i d)

theorem start (d : Fin (k+1)) : partialCycle (Fin.last k) d = 1 := by
  rw [partialCycle,max_eq_left (Fin.le_last d),cycle_one]

theorem finish (d : Fin (k+1)) : partialCycle 0 d = cycle d := by
  rw [partialCycle,max_eq_right (Fin.zero_le d)]

theorem advance (i : Fin k) (d : Fin (k+1)) :
    partialCycle i.castSucc d =
      if d < i.succ then Equiv.swap i.castSucc i.succ * partialCycle i.succ d
      else partialCycle i.succ d := by
  have h1 : i.castSucc.val = i.val := rfl
  have h2 : i.succ.val = i.val+1 := rfl
  unfold partialCycle
  split
  · rw [max_eq_left (show d ≤ i.castSucc by omega),max_eq_left (show d ≤ i.succ by omega),
      cycle_step]
  · rw [max_eq_right (show i.castSucc ≤ d by omega),max_eq_right (show i.succ ≤ d by omega)]

end FourierSchur.SmallFourier

end
end

-- Schur Pad Route
section

/-! Retain the length field and the padded sorted word while changing
the layout of the two Fourier indices. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.SchurPad
open Model NandCompiler BitCircuit RoutingCircuit GateBounds
open Tableaux hiding width
open LabelConversion (digits Packed pack_cost_zero unpack_cost_zero)
open DecodeWiring (Frame Slot slot)
variable {n k d : ℕ}

abbrev Key (n d : ℕ) := Pairs n × Word n (d+n)
abbrev Port (n d : ℕ) := Fin (n+1) × Word n (d+n) × Frame n

def port (f : Pairs n → Pairs n) (x : Key n d) : Port n d :=
  (x.1.1,x.2,frame (f x.1))

theorem port_code (f : Pairs n → Pairs n) (x : Key n d) :
    code (port f x) = join (code x.1.1) (join (code x.2) ((FourierCode.code n).output (f x.1))) := by
  rw [port,GridFlagAux.code_pair,GridFlagAux.code_pair,frame_code]
  rfl

theorem write {s : ℕ} {f g : Pairs n → Pairs n}
    (hc : From (fun p : Pairs n => (p.1,frame (f p))) (fun p => (p.1,frame (g p))) s) :
    From (@port n d f) (port g) s := by
  have h := From.self (@port n d f)
  have e := (h.fst.pair h.snd.snd).trans (hc.restrict (fun x : Key n d => x.1))
  exact (h.fst.pair (h.snd.fst.pair e.snd)).weaken (by omega)

def routePrice (n d : ℕ) := 192*((scanPrice n + frameBill n)+frameBill n) +
  3*(width (Port n d)+width (Port n d))

theorem route (n d : ℕ) :
    Reach (fun x : Key n d => ket (join (code x.1.1)
      (join (code x.2) ((FourierCode.code n).output x.1))))
      (fun x => ket (join (code x.1.1) (join (code x.2)
        ((FourierCode.code n).output (full x.1))))) (routePrice n d) := by
  have hf := write (d:=d) (f:=id) (g:=full) (forward n)
  have hg := write (d:=d) (f:=full) (g:=id) (backward n)
  have h := Reach.of_from hf hg
  simp only [port_code,id_eq] at h
  exact h

theorem width_port (n d : ℕ) :
    width (Port n d) = digits n + (n*Nat.clog 2 (d+n)+(n*4+1)*digits n) := by
  unfold Port DecodeWiring.Frame
  rw [width_product,width_product,width_function,Fintype.card_fin,LabelConversion.packed_width]
  rfl

end FourierSchur.SchurPad

end
end

-- Query Scan Route
section

/-! # Section 6.1. Return the scan fields to the original sites -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace FourierSchur.QueryScan
open RoutingCircuit RoutingRecord Capacity BitCircuit CosetRoute
open CosetCode (sortCost address Addr)
variable {n w d : ℕ}

theorem frame_cost (hn : 0 < n) (w : ℕ) :
    From (@src n w) frame (13*budget n w) := by
  have h := sorted_from hn w
  exact (h.fst.pair ((sorted_side hn w).pair h.snd)).weaken (by omega)

/-- Route any field back from the stable permutation, retaining only the
requested outputs. -/
theorem unroute [NeZero d] (hd : CosetCode.w d ≤ bits n) (f : Input n w → Fin n → Fin d)
    {p : ℕ} (h : From (@frame n w) (fun z => f z ∘ perm z) p) :
    From (@frame n w) f (p+budget n w) := by
  by_cases hn : n ≤ 1
  · simp only [perm_id _ (Or.inl hn),Equiv.coe_refl,Function.comp_id] at h
    exact h.weaken (Nat.le_add_right _ _)
  have h₀ := ((From.self (@frame n w)).snd.snd).pair h
  let t (z : Input n w) := (small (perm z),f z ∘ perm z)
  have hu := From.self t
  have hd' : CosetCode.w d ≤ CosetCode.w (2*n+1)+CosetCode.w n :=
    hd.trans (Nat.le_add_right _ _)
  have h' := h₀.trans (route_on (d:=2*n+1) (by omega) hd' perm _ hu.fst hu.snd)
  have hb := bill n w (2*n+1) (show bits n ≤ _ from Nat.le_add_left _ _)
  refine SparseLookup.from_eq (h'.weaken (t:=p+budget n w) (by omega)) ?_
  intro z
  funext i
  change f z (perm z ((perm z)⁻¹ i)) = f z i
  simp

theorem pair_cost (n w : ℕ) :
    From (@frame n w) (fun z i => address (pair z i)) (charge n w+budget n w) := by
  exact unroute (d:=2^CosetCode.w n) (address_width n) _ (names_cost n w)

def counters (z : Input n w) :=
  (fun i => address (pair z i),
   fun i => idx n (before z i false),
   fun i => idx n (before z i true),
   fun i => idx n (freq z i false),
   fun i => idx n (freq z i true))

theorem counter_cost (n w : ℕ) :
    From (@frame n w) counters (7*charge n w + 5*budget n w) := by
  have h (b : Bool) : From (@frame n w) (fun z i => idx n (before z i b))
      (charge n w+budget n w) :=
    unroute (d:=2*n+1) le_rfl _ (seen_cost n w b)
  have t (b : Bool) : From (@frame n w) (fun z i => idx n (freq z i b))
      (2*charge n w+budget n w) :=
    unroute (d:=2*n+1) le_rfl _ (both_cost n w b)
  exact ((pair_cost n w).pair ((h false).pair ((h true).pair
    ((t false).pair (t true))))).weaken (by omega)

end FourierSchur.QueryScan

end
end

-- Small Rows Scan
section

/-! A.7. The running number of drops fits the row index word. The scan
shares all previous sums, including the initial zero. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SmallRows
open Tableaux SmallCorner BitCircuit RoutingCircuit RoutingRecord RoutingNetwork Finset
open LabelConversion (idx digits idx_val idx_le Index plus plus_idx)
open AlphabetRestriction (lengths)
open scoped Classical
variable {k : ℕ}

abbrev Profile (k : ℕ) := Fin k → Index k
def readRow (x : Profile k) (i : ℕ) : Index k := if h : i < k then x ⟨i,h⟩ else idx k 0
def dropAt (x : Profile k) (i : ℕ) : Bool := decide (readRow x (i+1) < readRow x i)
def ranks (x : Profile k) : ℕ → Index k
  | 0 => idx k 0
  | n+1 => plus (ranks x n, if dropAt x n then idx k 1 else idx k 0)

theorem read_profile (s : Shape k) (i : ℕ) :
    readRow (profile s) i = idx k (lengths s i) := by
  unfold readRow
  split
  · rfl
  · rename_i h
    have hz : lengths s i = 0 := by
      by_contra! hh
      obtain ⟨a,ha,_⟩ := (at_position s i 0).mp (by omega)
      have := (row a).isLt
      omega
    rw [hz]

theorem drop_profile (s : Shape k) (i : ℕ) :
    dropAt (profile s) i = true ↔ lengths s (i+1) < lengths s i := by
  rw [dropAt,decide_eq_true_eq,read_profile,read_profile,Fin.lt_def,
    idx_val (length_le _ _),idx_val (length_le _ _)]

theorem rank_profile (s : Shape k) (n : ℕ) (hn : n ≤ k) :
    ranks (profile s) n = idx k (prior s n).card := by
  induction n with
  | zero => rw [ranks,prior_initial]
  | succ i ih =>
    have h : (prior s (i+1)).card = (prior s i).card +
        if dropAt (profile s) i then 1 else 0 := by
      simp only [drop_profile]
      exact prior_step s ⟨i,hn⟩
    have ht := prior_le s (i+1)
    rw [h] at ht
    rw [ranks,ih (by omega),h,← plus_idx ht]
    split <;> rfl

theorem read_cost (k i : ℕ) : HasCost (fun x : Profile k => readRow x i) 2 := by
  by_cases h : i < k
  · simp only [readRow,dif_pos h]
    exact ((HasCost.id _).get _).mono (by decide)
  · simp only [readRow,dif_neg h]
    exact HasCost.const _ _

theorem drop_cost (k i : ℕ) :
    HasCost (fun x : Profile k => dropAt x i) (2+2+(4*digits k+5)) := by
  have h := Fisher.word_lt (digits k)
  unfold Compare at h
  exact h.comp ((read_cost k i).pair (read_cost k (i+1)))

def rankStep (k : ℕ) := 2+2+(4*digits k+5) + (2+2) + digits k*3 + (6*digits k+2)

theorem rank_cost (k : ℕ) :
    HasCost (fun x : Profile k => take (k+1) (ranks x)) (2+k*rankStep k) := by
  let a := fun x : Profile k => x
  have h₀ : From a (fun x => ranks x 0) 2 := LabelConversion.fixed _ _
  have h : From a (fun x => take (k+1) (ranks x)) (2+k*rankStep k) := by
    apply PrefixCircuit.scan _ h₀
    intro i _
    let u := fun x => (a x,ranks x i)
    have hu := From.self u
    have hd := hu.fst.map (drop_cost k i)
    have ht := (hd.pair ((LabelConversion.fixed u (idx k 1)).pair
      (LabelConversion.fixed u (idx k 0)))).map (select (Index k))
    have hh := (hu.snd.pair ht).map (LabelConversion.plus_cost _)
    simp only [Index,SortedJoin.width_word,Nat.zero_add] at hh
    exact hh
  obtain ⟨g,hg,e⟩ := h
  exact (show g = _ from funext e) ▸ hg

end FourierSchur.SmallRows

end
end

-- Shuffle Encoding
section

/-!
# Lemma 4.4 in the isometric circuit model

The target coding includes the entire pair of a content and a word. The
logical map restricts the output to pairs with matching content.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Model FourierSchur.Coset FourierSchur.CosetCode
open FourierSchur.BitCircuit FourierSchur.NandCompiler
open FourierSchur.ShuffleRow FourierSchur.ShuffleControl
namespace FourierSchur.ShuffleEncoding

variable {I : Type} [Fintype I] {N k d u r : ℕ}

def encode (f : I → Bits N) (hf : Function.Injective f) : State I →ₗᵢ[ℂ] Space N where
  toFun ψ := ∑ i, ψ i • ket (f i)
  map_add' ψ φ := by simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c ψ := by
    simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.smul_sum,smul_smul]
  norm_map' ψ := ShuffleLift.norm_basis f hf (fun i => ψ i)

def startBits (u r : ℕ) (μ : Contents k d) : Bits (wires k d u r) :=
  join (code μ.val) (zeros _)

def pairBits (u r : ℕ) (p : Contents k d × Letters k d) : Bits (wires k d u r) :=
  join (code p.1.val) (payload u r p.2)

theorem start_inj (k d u r : ℕ) : Function.Injective (startBits (k := k) (d := d) u r) := by
  intro μ ν e
  exact Subtype.ext (Encoding.inj (Fisher.join_eq.mp e).1)

theorem data_inj (k d u r : ℕ) : Function.Injective (payload (k := k) (d := d) u r) := by
  intro x y e
  exact in_inj k d u (Fisher.join_eq.mp e).1

theorem pair_inj (k d u r : ℕ) : Function.Injective (pairBits (k := k) (d := d) u r) := by
  intro x y e
  obtain ⟨h,g⟩ := Fisher.join_eq.mp e
  exact Prod.ext (Subtype.ext (Encoding.inj h)) (data_inj k d u r g)

def input (k d u r : ℕ) := encode _ (start_inj k d u r)
def paired (k d u r : ℕ) := encode _ (pair_inj k d u r)
def data (k d u r : ℕ) := encode _ (data_inj k d u r)

def output (k d u r : ℕ) := (paired k d u r).comp
  ((Coset.retain k (Fin d)).comp (symmetric k (Fin d)))

theorem output_eq (u r : ℕ) (ψ : Row k d) :
    output k d u r ψ = ∑ μ, ψ μ • saved u r μ := by
  change (∑ p : Contents k d × Letters k d, Coset.retain k (Fin d)
    (symmetric k (Fin d) ψ) p • ket (pairBits u r p)) = _
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  have h (x : Letters k d) :
      (∑ μ : Contents k d, Coset.retain k (Fin d) (symmetric k (Fin d) ψ) (μ,x) •
        ket (pairBits u r (μ,x))) =
      (amp (Orbit (sort x))*ψ (sort x)) • ket (pairBits u r (sort x,x)) := by
    rw [Finset.sum_eq_single (sort x)]
    · rw [retained_shuffle,if_pos rfl]
    · intro μ _ hμ
      rw [retained_shuffle,if_neg hμ,zero_smul]
    · simp
  simp_rw [h]
  rw [← Fintype.sum_fiberwise sort]
  simp only [saved,Finset.smul_sum,smul_smul]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun x _ => ?_
  rw [x.property,mul_comm]
  rfl

theorem data_eq (u r : ℕ) (ψ : Row k d) :
    data k d u r (symmetric k (Fin d) ψ) = ∑ μ, ψ μ • uniformRow u r μ := by
  rw [← result_expansion]
  simp only [result,map_sum,map_smul,clean_ket]
  rfl

def rowStart (k d u r : ℕ) : Row k d →ₗᵢ[ℂ] Space (body k d u r) :=
  encode (fun μ : Contents k d => payload u r μ.val)
    ((data_inj k d u r).comp Subtype.val_injective)

def rowEnd (k d u r : ℕ) := (data k d u r).comp (symmetric k (Fin d))

theorem rowStart_eq (u r : ℕ) (ψ : Row k d) :
    rowStart k d u r ψ = clean _ r (initial u ψ) := by
  simp only [initial,map_sum,map_smul,clean_ket]
  rfl

theorem plain (k d : ℕ) (hd : 2 ≤ d) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    ∃ u r, body k d u r ≤ MultisetShuffle.budget k d δ ∧
      Within (rowStart k d u r) (rowEnd k d u r) (MultisetShuffle.budget k d δ) δ ∧
      Within (rowEnd k d u r) (rowStart k d u r) (MultisetShuffle.budget k d δ) δ := by
  obtain ⟨u,r,hw,_,_,_,_,D,hD,_,h⟩ := MultisetShuffle.shuffle k d hd δ hδ hδ'
  have hi : Implements D (rowStart k d u r) (rowEnd k d u r) δ := by
    intro ψ hψ
    change ‖run D (rowStart k d u r ψ) - data k d u r (symmetric k (Fin d) ψ)‖ ≤ δ
    rw [rowStart_eq,data_eq]
    have e := (h ψ).1
    rw [hψ,mul_one] at e
    exact e
  have hv : Within (rowStart k d u r) (rowEnd k d u r) (MultisetShuffle.budget k d δ) δ :=
    ⟨D,by exact_mod_cast hD,hi⟩
  exact ⟨u,r,le_trans (Nat.le_add_left _ _) hw,hv,hv.reverse⟩

theorem physical (k d : ℕ) (hd : 2 ≤ d) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    ∃ u r, wires k d u r ≤ MultisetShuffle.budget k d δ ∧
      Within (input k d u r) (output k d u r) (MultisetShuffle.budget k d δ) δ ∧
      Within (output k d u r) (input k d u r) (MultisetShuffle.budget k d δ) δ := by
  obtain ⟨u,r,hw,C,hC,_,h,_⟩ := MultisetShuffle.shuffle k d hd δ hδ hδ'
  have hi : Implements C (input k d u r) (output k d u r) δ := by
    intro ψ hψ
    rw [output_eq]
    have e := (h ψ).1
    rw [hψ,mul_one] at e
    exact e
  have hv : Within (input k d u r) (output k d u r) (MultisetShuffle.budget k d δ) δ :=
    ⟨C,by exact_mod_cast hC,hi⟩
  exact ⟨u,r,hw,hv,hv.reverse⟩

end FourierSchur.ShuffleEncoding

end
end

-- Tensor Bill
section

/-! # Lemma 3.3. Cost of the two row-compression passes

Each pass retains the original standard tableau and its shape. The two
shuffle calls are kept explicit. All other routing and count conversions
are bounded by one polynomial in the bit width of the square array. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
namespace FourierSchur.TensorBill
open BitCircuit TensorBundle
open TensorCall (Header)
open GateBounds (bits)
variable {l a : ℕ}

def exchange (l a : ℕ) :=
  3*(width ((Header l × Data l a) × RowWord l a) +
    width (Header l × TensorStable.Pair l a))

def routing (l a : ℕ) :=
  exchange l a + TensorStable.cost l a + 1000000000000*a^2*(Nat.clog 2 a+1)^3

def compression (l a : ℕ) (δ : ℝ) :=
  MultisetShuffle.budget l (a+1) δ + routing l a +
    MultisetShuffle.budget l ((a+1)*a) δ

def pass (l a : ℕ) (δ : ℝ) :=
  100000*l*(bits a+1) + compression l a δ +
    2000000000000*a^2*(bits a+1)^3 + 600*TensorRows.budget a

def fee (l a : ℕ) (δ : ℝ) := 2*pass l a δ

theorem exchange_bound (ha : 2 ≤ a) (hl : l ≤ a^2) :
    exchange l a ≤ 42*a^2*(Nat.clog 2 (a*a+1)+1) := by
  rw [sq] at hl ⊢
  let b := Nat.clog 2 (a*a+1)
  have hp : 0 < a*a := by positivity
  have hu : a ≤ a*a := Nat.le_mul_of_pos_right a (by omega)
  have h₁ : Nat.clog 2 (l+1) ≤ a*a*b :=
    (Nat.clog_mono_right 2 (Nat.succ_le_succ hl)).trans (Nat.le_mul_of_pos_left _ hp)
  have h₂ : l*Nat.clog 2 l ≤ a*a*b := Nat.mul_le_mul hl (Nat.clog_mono_right 2 (by omega))
  have h₃ : l*Nat.clog 2 a ≤ a*a*b := Nat.mul_le_mul hl (Nat.clog_mono_right 2 (by omega))
  have h₄ : l*Nat.clog 2 (a+1) ≤ a*a*b :=
    Nat.mul_le_mul hl (Nat.clog_mono_right 2 (Nat.succ_le_succ hu))
  have wf (n : ℕ) : width (Fin n) = Nat.clog 2 n := rfl
  simp only [exchange,Header,TensorStable.Pair,Data,RowWord,Coset.Word,width_product,
    LabelConversion.packed_width,width_function,Fintype.card_fin,wf]
  linarith only [h₁,h₂,h₃,h₄,hp]

theorem powers (ha : 2 ≤ a) (hl : l ≤ a^2) {i : ℕ} (hi : i ≤ 8) :
    l*(bits a+1)^i ≤ a^2*(Nat.clog 2 (a*a+1)+1)^8 := by
  have hu : a ≤ a*a := Nat.le_mul_of_pos_right a (by omega)
  have hb : bits a+1 ≤ Nat.clog 2 (a*a+1)+1 :=
    Nat.succ_le_succ (Nat.clog_mono_right 2 (by omega))
  exact Nat.mul_le_mul hl ((Nat.pow_le_pow_left hb i).trans
    (Nat.pow_le_pow_right (by omega) hi))

theorem fee_bound (ha : 2 ≤ a) (hl : l ≤ a^2) (δ : ℝ) :
    fee l a δ ≤ 10^22*a^2*(Nat.clog 2 (a*a+1)+1)^8 +
      2*(MultisetShuffle.budget l (a+1) δ + MultisetShuffle.budget l ((a+1)*a) δ) := by
  let b := Nat.clog 2 (a*a+1)+1
  have hp : 0 < b := Nat.succ_pos _
  have h₁ : l*(bits a+1) ≤ a^2*b^8 := by
    simpa only [pow_one] using powers ha hl (i:=1) (by decide)
  have h₂ := exchange_bound ha hl
  have h₃ := TensorStable.cost_le hl
  have h₄ := powers ha hl (i:=3) (by decide)
  have h₅ := powers ha (le_refl (a^2)) (i:=3) (by decide)
  have h₆ : a^2*b^6 ≤ a^2*b^8 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide))
  have h₇ : a^2*b ≤ a^2*b^8 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  have h₈ : 0 ≤ a^2*b^8 := Nat.zero_le _
  unfold fee pass compression routing TensorRows.budget
  unfold CosetCode.w at h₃
  dsimp only [b] at h₁ h₆ h₇ h₈
  unfold GateBounds.bits at *
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

end FourierSchur.TensorBill

end
end

-- Hodge Budget
section

/-! # D.3. A uniform size budget for both alternating preparations and the signed complement -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HodgeCircuit

def overhead (N : ℕ) := (N+1)*(Nat.clog 2 (N+1)+1)^3

def cost (N _d v : ℕ) (δ : ℝ) :=
  100000000000000*(N+1)*(Nat.clog 2 (N+1)+1)^3 +
    2*SchurFront.cosetBill N (v+N) (δ/2)

theorem estimate {N v : ℕ} (hv : v ≤ N) (d : ℕ) (δ : ℝ) :
    cost N d v δ ≤ (N+1)*(Nat.clog 2 (N+1)+1)^3 *
      (100000000000000 + 2*CosetFirst.polynomial (SchurFront.prec N (δ/2))) := by
  let L := Nat.clog 2 (N+1)+1
  have h : v+N ≤ 2^L := by
    unfold L
    rw [pow_succ]
    have hh := Nat.le_pow_clog (by decide : 1 < 2) (N+1)
    omega
  have hm : N*Nat.clog 2 (v+N) ≤ (N+1)*L^3 :=
    Nat.mul_le_mul (Nat.le_succ _) ((Nat.clog_le_of_le_pow h).trans
      (Nat.le_self_pow (by decide) _))
  let P := CosetFirst.polynomial (SchurFront.prec N (δ/2))
  unfold cost SchurFront.cosetBill
  change 100000000000000*(N+1)*L^3 + 2*(N*Nat.clog 2 (v+N)*P) ≤
    (N+1)*L^3*(100000000000000 + 2*P)
  nlinarith only [Nat.mul_le_mul_right P hm]

theorem image_width (N : ℕ) : CosetCode.m N ≤ 2*overhead N := by
  apply (CosetFrame.source_width N).trans
  rw [mul_assoc,overhead]
  exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.le_succ _)
    ((Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)))

end FourierSchur.HodgeCircuit

end
end

-- Hodge Lift
section

/-! # D.3. Lifting controlled preparations with no factor depending on the number of controls -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped Classical InnerProductSpace
namespace FourierSchur.HodgeLift
open Model NandCompiler Control GridFlagAux ShuffleLift BitCircuit
variable {I X : Type} [Fintype I] {t n m N B : ℕ} {δ : ℝ}

theorem orthogonal (e : Layout N n t) {r s : Bits t} (hne : r ≠ s) (x y : Space n) :
    ⟪slot e r x,slot e s y⟫_ℂ = 0 := by
  rw [← (split e).inner_map_map,PiLp.inner_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [slot_block,slot_block]
  by_cases hj : j = r
  · subst j; simp [hne]
  · simp [hj]

theorem norm_sq (e : Layout N n t) (r : I → Bits t) (hr : Function.Injective r)
    (x : I → Space n) :
    ‖∑ i, slot e (r i) (x i)‖^2 = ∑ i, ‖x i‖^2 := by
  apply Complex.ofReal_injective
  have he (z : Space N) : (‖z‖:ℂ)^2 = ⟪z,z⟫_ℂ := (inner_self_eq_norm_sq_to_K z).symm
  rw [Complex.ofReal_pow,he,Complex.ofReal_sum,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum,Finset.sum_eq_single i,inner_self_eq_norm_sq_to_K,LinearIsometry.norm_map,
    Complex.ofReal_pow]
  · rfl
  · exact fun j _ hj => orthogonal e (hr.ne hj.symm) _ _
  · simp

theorem error (e : Layout N n t) (r : I → Bits t) (hr : Function.Injective r)
    (x : I → Space n) (h : ∀ i, ‖x i‖ ≤ δ) (hδ : 0 ≤ δ)
    (a : I → ℂ) (ha : ∑ i, ‖a i‖^2 = 1) :
    ‖∑ i, a i • slot e (r i) (x i)‖ ≤ δ := by
  simp only [← map_smul]
  apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
  rw [norm_sq e r hr]
  calc
    _ ≤ ∑ i, ‖a i‖^2 * δ^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul,mul_pow]
      gcongr
      exact h i
    _ = δ^2 := by rw [← Finset.sum_mul,ha,one_mul]

def mix (u : I → Space n) (a : X → I → ℂ) (x : X) := ∑ i, a x i • u i

theorem exact_mix {u : I → Space n} {v : I → Space m}
    (h : Reach u v B) (a : X → I → ℂ) : Reach (mix u a) (mix v a) B := by
  obtain ⟨W,hx,hy,h₁,h₂,c,hc,he⟩ := h
  exact ⟨W,hx,hy,h₁,h₂,c,hc,by simp only [mix,map_sum,map_smul,he,implies_true]⟩

def passive (r : I → Bits t) (u : I → Space n) (i : I) :=
  slot (turn (flat t n)) (r i) (u i)

theorem coherent {u : I → Space n} {v : I → Space m}
    (h : Close u v B δ) (hδ : 0 ≤ δ) (r : I → Bits t) (hr : Function.Injective r)
    (a : X → I → ℂ) (ha : ∀ x, ∑ i, ‖a x i‖^2 = 1) :
    Close (mix (passive r u) a) (mix (passive r v) a) B δ := by
  obtain ⟨W,hn,hm,h₁,h₂,c,hc,he⟩ := h
  refine ⟨t+W,Nat.add_le_add_left hn t,Nat.add_le_add_left hm t,by omega,by omega,
    place (turn (flat t W)) c,by rw [place_length]; exact hc,fun x => ?_⟩
  have hf := error (turn (flat t W)) r hr
    (fun i => run c (ReachPad hn (u i)) - ReachPad hm (v i)) he hδ (a x) (ha x)
  simp only [map_sub,smul_sub,Finset.sum_sub_distrib] at hf
  have hl (i : I) := Reach.pad_front hn (r i) (u i)
  have hj (i : I) := Reach.pad_front hm (r i) (v i)
  simp only [mix,passive,map_sum,map_smul,hl,hj,slot_run]
  exact hf

theorem code_prod {A B : Type} [Encoding A] [Encoding B] (a : A) (b : B) :
    code (a,b) = join (code a) (code b) := by rw [code_pair]; rfl

end FourierSchur.HodgeLift

end
end

-- Hodge Prepare
section

/-! Lemma 5.2 and (D.6). Unsigned preparation of all column orders.
A sorted input has a single occupied content block. Its support inside
the permutation register is exactly the subgroup preserving that input. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped Classical
namespace FourierSchur.HodgePrepare
open Model NandCompiler BitCircuit Coset CosetCode
open RectSpec (Stab)
open SchurFront (UnitInput letters imageState cosetBill)
variable {k N v : ℕ} (hk : k ≤ N) (m : Letters k v)

def delta (x : Letters k v) : ℂ := if x = m then 1 else 0

theorem single {E : Type} [AddCommMonoid E] [Module ℂ E] (f : Letters N (v+N) → E) :
    ∑ x, CosetPad.input hk (delta m) x • f x = f (CosetPad.pad hk m) := by
  rw [CosetPad.sum_input,Finset.sum_eq_single m]
  · simp [delta]
  · intro y _ hy
    simp [delta,hy]
  · simp

def basis : UnitInput N (v+N) :=
  ⟨CosetPad.input hk (delta m),by
    rw [SchurFront.input_expansion,single]
    simp [ket]⟩

theorem basis_letters : letters (basis hk m).val = ket (code (CosetPad.pad hk m)) :=
  single hk m (fun x => ket (code x))

theorem stabilizer_amp (hm : Monotone m) :
    amp (Stabilizer (⟨m,hm⟩ : Sorted k (Fin v))) = amp (Stab m) := by
  unfold amp
  rw [show Fintype.card (Stabilizer (⟨m,hm⟩ : Sorted k (Fin v))) = Fintype.card (Stab m) from
    Fintype.card_congr (stabilizeRight (⟨m,hm⟩ : Sorted k (Fin v)))]

theorem recover (hm : Monotone m) (g : Perm k) :
    (Coset.recover (⟨m,hm⟩ : Sorted k (Fin v)) g).val = m ↔ m ∘ g = m := by
  simp only [Coset.recover,move,inv_inv]

theorem block {E : Type} [AddCommMonoid E] [Module ℂ E] (hm : Monotone m)
    (f : Sorted k (Fin v) → Perm k → E) :
    ∑ μ, ∑ g, fullJ (delta m) μ g • f μ g =
      ∑ p : Stab m, amp (Stab m) • f ⟨m,hm⟩ p.val := by
  rw [Finset.sum_eq_single (⟨m,hm⟩ : Sorted k (Fin v))]
  · symm
    refine Fintype.sum_of_injective (fun p : Stab m => p.val) Subtype.val_injective _ _ ?_ ?_
    · intro g hg
      have he : (Coset.recover (⟨m,hm⟩ : Sorted k (Fin v)) g).val ≠ m :=
        fun e => hg ⟨⟨g,(recover m hm g).mp e⟩,rfl⟩
      rw [fullJ,J,delta,if_neg he,mul_zero,zero_smul]
    · intro p
      rw [fullJ,J,delta,if_pos ((recover m hm _).mpr p.property),mul_one,stabilizer_amp]
  · intro μ _ hn
    apply Finset.sum_eq_zero
    intro g _
    have he : (Coset.recover μ g).val ≠ m := by
      intro h
      have hs := (Coset.recover μ g).property
      rw [h] at hs
      exact hn (hs.symm.trans (sort_id (⟨m,hm⟩ : Sorted k (Fin v))))
    rw [fullJ,J,delta,if_neg he,mul_zero,zero_smul]
  · simp

theorem code_pair {A B : Type} [Encoding A] [Encoding B] (x : A) (y : B) :
    code (x,y) = join (code x) (code y) := by
  change Fin.append (code x) (code y) = _
  apply bits_ext
  · intro i
    change Fin.append (code x) (code y) (Fin.castAdd (BitCircuit.width B) i) = _
    rw [Fin.append_left,join_left]
  · intro i
    change Fin.append (code x) (code y) (Fin.natAdd (BitCircuit.width A) i) = _
    rw [Fin.append_right,join_right]

theorem basis_output (hm : Monotone m) :
    imageState (basis hk m).val =
      ∑ p : Stab m, amp (Stab m) •
        ket (code (CosetPad.pad hk m,images (CosetPad.perm hk p.val))) := by
  let f := fun (μ : Sorted N (Fin (v+N))) (g : Perm N) =>
    ket (join (code μ.val) (code (images g)))
  simp only [code_pair]
  exact (CosetPad.sum_output hk (delta m) f).trans
    (block m hm (fun μ g => f (CosetPad.sorted hk μ) (CosetPad.perm hk g)))

theorem prepare {X : Type} {N v : ℕ} (hN : 2 ≤ N) (k : X → ℕ)
    (hk : ∀ i, k i ≤ N) (m : ∀ i, Tableaux.Word (k i) v) (hm : ∀ i, Monotone (m i))
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    Close (fun i => ket (code (CosetPad.pad (hk i) (m i))))
      (fun i => ∑ p : Stab (m i), amp (Stab (m i)) •
        ket (code (CosetPad.pad (hk i) (m i),images (CosetPad.perm (hk i) p.val))))
      (CosetCode.m N + cosetBill N (v+N) δ) δ := by
  have h := (SchurFront.coset N (v+N) hN (by omega) δ hδ hδ').reindex
    (fun i => basis (hk i) (m i))
  have ho (i : X) := basis_output (hk i) (m i) (hm i)
  simp only [basis_letters,ho] at h
  exact h

end FourierSchur.HodgePrepare

end
end

-- Schur Front
section

/-! # Section 3.1. From a normalized input word to coherent full-size Fourier frames -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.SchurFront
open Model NandCompiler GateBounds BitCircuit
open Tableaux (Word)
open Coset (Sorted Perm fullJ)
open CosetCode (images)
open ShuffleLift (slot_ket)
open GridFlagAux (pack_turn)
open scoped Classical

def budget (n d : ℕ) (δ : ℝ) :=
  n*Nat.clog 2 d*CosetFirst.polynomial (Nat.clog 2 ⌈((n:ℝ)+2)/δ⌉₊+5)
    + 6*n*Nat.clog 2 d + 2715*n*Nat.clog 2 (n+1)

theorem framing (n d : ℕ) :
    Reach (fun a : UnitInput n d => imageState a.val)
      (fun a => ∑ μ : Sorted n (Fin d), ∑ g : Perm n, fullJ a.val μ g •
        ket (join (code μ.val) ((FourierCode.code n).input ⟨Fin.last n,g⟩)))
      (2709*n*Nat.clog 2 (n+1)) := by
  have hr := ((CosetFrame.convert n).reindex
    (fun p : Sorted n (Fin d) × Perm n => p.2)).left (fun p => code p.1.val)
  obtain ⟨N,hx,hy,hn,hm,c,hc,he⟩ := hr
  have hk (μ : Sorted n (Fin d)) (g : Perm n) :
      run c (ReachPad hx (ket (join (code μ.val) (code (images g))))) =
        ReachPad hy (ket (join (code μ.val) ((FourierCode.code n).input ⟨Fin.last n,g⟩))) := by
    have h := he (μ,g)
    simp only [slot_ket,pack_turn] at h
    exact h
  refine ⟨N,hx,hy,hn,hm,c,hc,fun a => ?_⟩
  simp only [imageState,map_sum,map_smul,hk]

theorem price (n d : ℕ) (δ : ℝ) :
    4*n*bits n+6*n*bits d+(CosetCode.m n+cosetBill n d δ)+2709*n*Nat.clog 2 (n+1) ≤
      budget n d δ := by
  have hm := CosetFrame.source_width n
  have hn : n*Nat.clog 2 n ≤ n*Nat.clog 2 (n+1) :=
    Nat.mul_le_mul_left n (Nat.clog_mono_right 2 (Nat.le_succ n))
  unfold budget cosetBill prec bits at *
  simp only [Nat.mul_assoc] at hm ⊢
  omega

theorem front (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) (δ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    Close (fun a : UnitInput n d => load (SchurCode.code n d).input a.val)
      (fun a => ∑ μ : Sorted n (Fin d), ∑ g : Perm n, fullJ a.val μ g •
        ket (join (code μ.val) ((FourierCode.code n).input ⟨Fin.last n,g⟩)))
      (budget n d δ) δ := by
  have h := ((input n d).close.trans (coset n d hn hd δ hδ hδ')).trans (framing n d).close
  exact h.mono (price n d δ) (by simp)

end FourierSchur.SchurFront

end
end

-- Krovi Fixed
section

/-! Appendix J. The single unrestricted F_n on the image-list and
entry-ordered tableau codes, with the length field fixed to n. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.Krovi
open scoped Classical
open Model Tableaux GateBounds SchurSlice NandCompiler
variable {n a : ℕ} {δ : ℝ}

def embed (x : Perm n → ℂ) : Images n → ℂ :=
  slice (A:=fun i : Fin (n+1) => Perm i.val) x

def source (x : Perm n → ℂ) : Space (W n) := load (FourierCode.code n).input (embed x)
def target (x : Perm n → ℂ) : Space (W n) :=
  load (FourierCode.code n).output (qft YoungForm.young (embed x))

theorem image_list (x : Perm n → ℂ) :
    source x = ∑ g, x g • ket ((FourierCode.code n).input ⟨Fin.last n,g⟩) :=
  slice_load _ _

theorem tableau_pairs (x : Perm n → ℂ) :
    target x = ∑ L : FourierLabel n, (∑ g : Perm n,
      (fourier (YoungForm.young n) L g : ℂ) * x g) •
      ket ((FourierCode.code n).output ⟨Fin.last n,L⟩) := by
  let f := fun L : FourierLabel n => ∑ g : Perm n, (fourier (YoungForm.young n) L g : ℂ) * x g
  have he : qft YoungForm.young (embed x) =
      slice (A:=fun i : Fin (n+1) => FourierLabel i.val) f := by
    funext ⟨i,L⟩
    by_cases h : i = Fin.last n
    · subst i
      simp only [qft,embed,slice,dite_true]
      rfl
    · simp [qft,embed,slice,h]
  rw [target,he,slice_load]
  rfl

/-- The input ranges over all n-permutation amplitudes. There is no
width, height, or support promise within that length. -/
def Fourier (n a : ℕ) (c : Circuit (W n+a)) (δ : ℝ) : Prop :=
  ∀ x : Perm n → ℂ, ‖source x‖ = 1 →
    ‖run c (clean _ a (source x)) - clean _ a (target x)‖ ≤ δ

theorem from_full {g : ℝ} (h : (full Main.data n).has g δ) :
    ∃ a, ∃ c : Circuit (W n+a), (c.length:ℝ) ≤ g ∧ Fourier n a c δ := by
  obtain ⟨a,c,hc,e⟩ := h
  exact ⟨a,c,hc,fun x hx => e _ _ (Main.qft_valid (embed x)) hx⟩

theorem relative {c : Circuit (W n+a)} (hc : Fourier n a c δ) (x : Perm n → ℂ) :
    ‖run c (clean _ a (source x)) - clean _ a (target x)‖ ≤ δ * ‖source x‖ := by
  by_cases hz : ‖source x‖ = 0
  · have ht : ‖target x‖ = 0 := by
      rw [target,Coherent.load_norm,Coherent.qft_norm,← Coherent.load_norm (FourierCode.code n).input]
      exact hz
    simp [norm_eq_zero.mp hz,norm_eq_zero.mp ht]
  let z : ℂ := (‖source x‖ : ℂ)⁻¹
  have h₁ : ‖z‖ = ‖source x‖⁻¹ := by simp [z]
  have hz' : embed (z • x) = z • embed x := by
    funext j
    simp only [embed,slice,Pi.smul_apply]
    split <;> simp
  have hs : source (z • x) = z • source x := by rw [source,hz',Physical.load_smul]; rfl
  have ht : target (z • x) = z • target x := by
    rw [target,target,hz',← Coherent.transform_apply,Matrix.mulVec_smul,Coherent.transform_apply,
      Physical.load_smul]
  have h₂ : ‖source (z • x)‖ = 1 := by rw [hs,norm_smul,h₁,inv_mul_cancel₀ hz]
  have hh := hc _ h₂
  rw [hs,ht,map_smul,map_smul,map_smul,← smul_sub,norm_smul,h₁] at hh
  rw [mul_comm]
  exact (inv_mul_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp hh

/-- Existence of a physical oracle, independent of any fast-QFT theorem.
Exact synthesis here is exponential and is charged only to the oracle. -/
def fullIsometry (n : ℕ) :
    Physical.support (FourierCode.code n).input →ₗᵢ[ℂ] Space (W n) where
  toFun x := load (FourierCode.code n).output
    (qft YoungForm.young (Physical.read (FourierCode.code n).input x.val))
  map_add' x y := by
    have hr : Physical.read (FourierCode.code n).input (x+y).val =
        Physical.read (FourierCode.code n).input x.val +
          Physical.read (FourierCode.code n).input y.val := rfl
    rw [hr,← Coherent.transform_apply,Matrix.mulVec_add,Coherent.transform_apply,
      Coherent.transform_apply,Physical.load_add]
  map_smul' z x := by
    have hr : Physical.read (FourierCode.code n).input (z • x).val =
        z • Physical.read (FourierCode.code n).input x.val := rfl
    rw [hr,← Coherent.transform_apply,Matrix.mulVec_smul,Coherent.transform_apply,
      Physical.load_smul,RingHom.id_apply]
  norm_map' x := by
    change ‖load (FourierCode.code n).output (qft YoungForm.young
      (Physical.read (FourierCode.code n).input x.val))‖ = _
    rw [Coherent.load_norm,Coherent.qft_norm,← Coherent.load_norm (FourierCode.code n).input,
      Physical.load_read _ x.property]
    rfl

theorem exact_oracle (hn : 2 ≤ n) :
    ∃ c : Circuit (W n + 0), c.length ≤ 90^(W n) ∧ Fourier n 0 c 0 := by
  have hw : 0 < W n := by
    rw [W,FourierCode.wires]
    have : 0 < Nat.clog 2 (n+1) := Nat.clog_pos (by decide) (by omega)
    positivity
  let u := fullIsometry n
  obtain ⟨c,hc,he⟩ := Synthesis.exact_bound hw (u.extend.toLinearIsometryEquiv rfl)
  refine ⟨c,hc,fun x _ => ?_⟩
  have h₀ (v : Space (W n)) : clean (W n) 0 v = v :=
    (congrArg (fun e : Space (W n) →ₗᵢ[ℂ] Space (W n) => e v)
      (ReachPad_add (n:=W n) 0)).symm.trans (ReachPad_self _)
  rw [h₀,h₀]
  let w : Physical.support (FourierCode.code n).input := ⟨source x,Physical.load_mem _ _⟩
  have hh : run c (source x) = target x := by
    rw [he]
    change u.extend w.val = _
    rw [u.extend_apply w]
    change load (FourierCode.code n).output (qft YoungForm.young
      (Physical.read (FourierCode.code n).input (load (FourierCode.code n).input (embed x)))) = _
    rw [Physical.read_load]
    rfl
  rw [hh,sub_self,norm_zero]

end FourierSchur.Krovi

end
end

-- Schur Control
section

/-! # Orthogonal control of a single circuit at all lengths and weights -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SchurControl
open Model Control NandCompiler GridFlagAux
open ShuffleLift (slot slot_run slot_block slot_ket)
open scoped InnerProductSpace Classical
variable {I : Type} [Fintype I] {n N t : ℕ}

def store (r : I → Bits t) (x : I → Space n) :=
  ∑ i, slot (turn (flat t n)) (r i) (x i)

def carry (t : ℕ) (c : Circuit N) := place (turn (flat t N)) c

theorem length (t : ℕ) (c : Circuit N) : (carry t c).length = c.length := place_length _ _

theorem energy (r : I → Bits t) (hr : Function.Injective r) (x : I → Space n) :
    ‖store r x‖^2 = ∑ i, ‖x i‖^2 := by
  rw [store,UniformDigit.pythagoras]
  · simp only [LinearIsometry.norm_map]
  intro i j hij
  rw [← (split (turn (flat t n))).inner_map_map,PiLp.inner_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [slot_block,slot_block]
  by_cases hl : l = r i
  · simp [hl,hr.ne hij]
  · simp [hl]

theorem difference (h : n ≤ N) (r : I → Bits t) (hr : Function.Injective r)
    (x y : I → Space n) (c : Circuit N) :
    ‖run (carry t c) (ReachPad (Nat.add_le_add_left h t) (store r x)) -
       ReachPad (Nat.add_le_add_left h t) (store r y)‖^2 =
       ∑ i, ‖run c (ReachPad h (x i)) - ReachPad h (y i)‖^2 := by
  rw [← energy r hr (fun i => run c (ReachPad h (x i)) - ReachPad h (y i))]
  have pad (b : Bits t) (v : Space n) :
      ReachPad (Nat.add_le_add_left h t) (slot (turn (flat t n)) b v) =
        slot (turn (flat t N)) b (ReachPad h v) := Reach.pad_front h b v
  simp only [carry,store,map_sum,pad,slot_run,map_sub,Finset.sum_sub_distrib]

end FourierSchur.SchurControl

end
end

-- Decode Physical
section

/-! # Theorem 4.2. A physical decoder

Pre- and postprocessing are exact. The sole error is the coherent
preparation error for the adjoint operation. The second Fourier index
remains a spectator throughout this inverse preparation. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.DecodePhysical
open Model BitCircuit NandCompiler Control
open Tableaux hiding width
open DecodeBridge
open LabelConversion (tableau)
open RefineCode (Label Tab Data tab data Prepared)
open ShuffleLift (slot slot_ket)
open GridFlagAux (turn pack_turn code_pair)
open CosetPhysical (back front)
variable {n d a K : ℕ} {δ : ℝ}

abbrev W (n d : ℕ) := width (Input n d)
abbrev Q (n d a : ℕ) := width (Data n d)+width (Tab n)+a
abbrev M (n d a : ℕ) := width (Stage n d a)
abbrev R (n d a : ℕ) := width (Tab n) + cost n d a + W n d
abbrev extra (n d a : ℕ) := M n d a + cost n d a

def layout (n d a : ℕ) : Layout (W n d + extra n d a) (Q n d a) (R n d a) :=
  nest (turn (flat (W n d) (extra n d a)))
    (nest (flat (M n d a) (cost n d a)) (flat (Q n d a) (width (Tab n))))

def held (a : ℕ) (l : SchurLabel n d) : Bits (R n d a) :=
  pack (flat (width (Tab n)+cost n d a) (W n d)) (zeros (W n d))
    (pack (flat (width (Tab n)) (cost n d a)) (zeros (cost n d a)) (code (tab l.2.2)))

theorem held_label (n d a : ℕ) :
    Function.Injective (fun l : SchurLabel n d => (held a l,tableau l)) := by
  rintro ⟨s,G,P⟩ ⟨t,H,Y⟩ h
  obtain ⟨hh,ht⟩ := Prod.mk.inj h
  obtain ⟨e,f⟩ := Sigma.mk.inj ht
  change s = t at e
  subst t
  have hG : G = H := eq_of_heq f
  subst H
  have hv : code (tab P) = code (tab Y) := by
    simp only [held,GridFlagAux.pack_eq] at hh
    exact hh.2.2
  have he : P.val.symm = Y.val.symm :=
    Equiv.ext fun i => Subtype.ext (congrFun (Encoding.inj hv) i)
  have hP : P = Y := Subtype.ext (by simpa using congrArg Equiv.symm he)
  rw [hP]

theorem placement (a : ℕ) (l : SchurLabel n d) (T : Tab n) :
    slot (layout n d a) (held a l)
      (clean _ a (ket (join (code (data (tableau l))) (code T)))) =
    back (code ((((data (tableau l),T),FisherParallel.Raw.mk (zeros a)),tab l.2.2)))
      (W n d) (cost n d a) := by
  rw [clean_ket,slot_ket,code_pair,code_pair,code_pair]
  unfold layout held
  rw [pack_nest,pack_turn,pack_nest]
  rfl

def srcBit (l : SchurLabel n d) (T : SYT l.1) : Bits (W n d) :=
  join (code (letters l.2.1)) ((FourierCode.code n).output ⟨Fin.last n,l.1,T,l.2.2⟩)

/-- The exact joint coset/Fourier output before the decoder. -/
def src (l : SchurLabel n d) : Space (W n d) :=
  ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2.1).coeff T : ℂ) •
    ket (srcBit l T)

def dst (l : SchurLabel n d) : Space (W n d) := ket (endCode l)

def act (a : ℕ) (f : Label n d → Space (width (Data n d)+width (Tab n))) (l : SchurLabel n d) :=
  slot (layout n d a) (held a l) (clean _ a (f (tableau l)))

theorem in_bridge (hn : 2 ≤ n) (hd : 2 ≤ d) (a : ℕ) :
    ∃ c : Circuit (W n d + extra n d a), c.length ≤ cost n d a ∧
      ∀ l, run c (clean _ (extra n d a) (src l)) = act a RefineCode.target l := by
  obtain ⟨c,hc,h⟩ := CosetPhysical.bridge (DecodeBridge.first hn hd a)
  refine ⟨c,hc,?_⟩
  intro l
  simp only [src,act,RefineCode.target,map_sum,map_smul,tableau]
  apply Finset.sum_congr rfl
  intro T _
  by_cases hT : Refines l.2.1 T
  · apply congrArg ((· • ·) ((Canonical.vectors l.1 l.2.1).coeff T : ℂ))
    let x : Point n d := ⟨l,T,hT⟩
    have he := h x
    rw [startCode_eq] at he
    rw [clean_ket]
    exact he.trans (placement a l (tab T)).symm
  · simp only [(Canonical.vectors l.1 l.2.1).support T hT,Complex.ofReal_zero,zero_smul]

theorem out_bridge (n d a : ℕ) :
    ∃ c : Circuit (W n d + extra n d a), c.length ≤ cost n d a ∧
      ∀ l, run c (clean _ (extra n d a) (dst l)) = act a RefineCode.source l := by
  obtain ⟨c,hc,h⟩ := change_width (DecodeBridge.last n d a) (output_width n d)
  refine ⟨c,hc,?_⟩
  intro l
  have he := h l
  rw [endCode_eq] at he
  rw [dst,clean_ket]
  apply he.trans
  have e := placement a l (emptyTab n)
  rw [empty_code] at e
  exact e.symm

theorem compile (hn : 2 ≤ n) (hd : 2 ≤ d) (hδ : 0 ≤ δ) (hp : Prepared n d K δ) :
    ∃ a, a ≤ K ∧ ∃ c : Circuit (W n d + extra n d a),
      c.length ≤ 2*cost n d a + K ∧
      ∀ α : SchurLabel n d → ℂ,
        ‖run c (clean _ (extra n d a) (∑ l, α l • src l)) -
          clean _ (extra n d a) (∑ l, α l • dst l)‖ ≤ δ * ‖WithLp.toLp 2 α‖ := by
  obtain ⟨a,ha,p,hp,h⟩ := hp
  obtain ⟨c,hc,h₁⟩ := in_bridge hn hd a
  obtain ⟨u,hu,h₂⟩ := out_bridge n d a
  let e := layout n d a
  refine ⟨a,ha,(c ++ dagger (place e p)) ++ dagger u,?_,?_⟩
  · rw [List.length_append,List.length_append,dagger_cost,dagger_cost,place_length]
    omega
  intro α
  rw [run_append,run_dagger,← (run u).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,run_append]
  simp only [map_sum,map_smul,h₁,h₂]
  have step := fun (f : SchurLabel n d → Space (W n d + extra n d a)) =>
    show (∑ l, α l • run (dagger (place e p)) (f l)) =
        run (dagger (place e p)) (∑ l, α l • f l) by simp only [map_sum,map_smul]
  rw [step (act a RefineCode.target)]
  apply DecodeControl.unprepare e p (fun l => clean _ a (RefineCode.source l))
    (fun l => clean _ a (RefineCode.target l)) hδ _ (held a) tableau (held_label n d a) α
  intro ψ
  simpa only [map_sum,map_smul] using h ψ

end FourierSchur.DecodePhysical

end
end
