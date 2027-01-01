import FourierSchur.Interactions.PhaseLogBounds
import Init.Data.BitVec.Bitblast
import Mathlib.Tactic.Linarith
import FourierSchur.MatrixMultiplication.RationalRank
import FourierSchur.Discretization.GridCutoffKernel
import FourierSchur.Uniformity.ReversibleEvaluation
import FourierSchur.HarmonicAnalysis.PulseGridBoxes
import FourierSchur.Foundations.GateBounds
import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.RepresentationTheory.SchurEncoding
import FourierSchur.Hecke.Reduction
import FourierSchur.CircuitPrimitives.ElementarySeries
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Basis
import FourierSchur.RepresentationTheory.YoungClassification
import FourierSchur.Synthesis.DenseLibrary
import FourierSchur.Discretization.GridGroverInput
import Mathlib.Analysis.Calculus.Deriv.Mul
set_option Elab.async true

-- Bit Arithmetic
section

/-! Boolean circuits for fixed-width modular addition and multiplication (§8.2).
Carry propagation uses one copy of the incoming carry. All intermediate words
in multiplication have the same width as the two inputs. -/

set_option autoImplicit false

namespace FourierSchur.BitArithmetic

open BitCircuit

abbrev Input (w : ℕ) := BitVec w × BitVec w

theorem gate {A : Type} [Encoding A] {f g : A → Bool} {s t : ℕ}
    (o : Bool → Bool → Bool) (hf : HasCost f s) (hg : HasCost g t) :
    HasCost (fun x => o (f x) (g x)) (s + t + 1) :=
  (HasCost.binary o).comp (hf.pair hg)

theorem majority (a b c : Bool) :
    Bool.atLeastTwo a b c = ((a && b) || ((a ^^ b) && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem carry (w i : ℕ) (hi : i ≤ w) :
    HasCost (fun z : Input w => BitVec.carry i z.1 z.2 false) (4*i + 2) := by
  induction i with
  | zero =>
    simp only [BitVec.carry_zero]
    exact HasCost.const (Input w) false
  | succ i ih =>
    simp only [BitVec.carry_succ, majority]
    have hx := (HasCost.fst (BitVec w) (BitVec w)).bit ⟨i,hi⟩
    have hy := (HasCost.snd (BitVec w) (BitVec w)).bit ⟨i,hi⟩
    exact (gate (· || ·) (gate (· && ·) hx hy)
      (gate (· && ·) (gate (· ^^ ·) hx hy) (ih (by omega)))).mono (by omega)

theorem add (w : ℕ) :
    HasCost (fun z : BitVec w × BitVec w => z.1 + z.2) (8 * (w+1)^2) := by
  refine (HasCost.ofBits (f := fun z : Input w => z.1 + z.2)
    (s := 4*w+4) ?_).mono (by nlinarith)
  intro i
  simp only [BitVec.getLsbD_add i.isLt]
  have hx := (HasCost.fst (BitVec w) (BitVec w)).bit i
  have hy := (HasCost.snd (BitVec w) (BitVec w)).bit i
  exact (gate (· ^^ ·) hx (gate (· ^^ ·) hy (carry w i.val i.isLt.le))).mono (by omega)

theorem multiplier_bit (w i : ℕ) :
    HasCost (fun z : Input w => z.2.getLsbD i) 2 := by
  by_cases h : i < w
  · exact ((HasCost.snd (BitVec w) (BitVec w)).bit ⟨i,h⟩).mono (by decide)
  · simp only [BitVec.getLsbD_of_ge _ i (Nat.le_of_not_lt h)]
    exact HasCost.const _ false

theorem shift_bit (w i : ℕ) (j : Fin w) :
    HasCost (fun z : Input w => (z.1 <<< i).getLsbD j.val) 2 := by
  by_cases h : j.val < i
  · simp only [BitVec.getLsbD_shiftLeft, h, decide_true, Bool.not_true, Bool.and_false,
      Bool.false_and]
    exact HasCost.const _ false
  · simp only [BitVec.getLsbD_shiftLeft, j.isLt, h, decide_true, decide_false, Bool.not_false,
      Bool.true_and]
    exact ((HasCost.fst (BitVec w) (BitVec w)).bit ⟨j.val-i,by omega⟩).mono (by decide)

theorem partial_product (w i : ℕ) :
    HasCost (fun z : Input w => if z.2.getLsbD i then z.1 <<< i else 0) (5*w) := by
  refine (HasCost.ofBits (f := fun z : Input w =>
    if z.2.getLsbD i then z.1 <<< i else 0) (s := 5) ?_).mono (Nat.mul_comm _ _).le
  intro j
  have he : (fun z : Input w =>
      (if z.2.getLsbD i then z.1 <<< i else 0).getLsbD j.val) =
      (fun z : Input w => z.2.getLsbD i && (z.1 <<< i).getLsbD j.val) := by
    funext z
    cases z.2.getLsbD i <;> simp
  rw [he]
  exact gate (· && ·) (multiplier_bit w i) (shift_bit w i j)

theorem partial_mul (w s : ℕ) :
    HasCost (fun z : Input w => BitVec.mulRec z.1 z.2 s) (16*(w+1)^2*(s+1)) := by
  induction s with
  | zero =>
    simp only [BitVec.mulRec_zero_eq]
    simpa only [BitVec.shiftLeft_zero] using
      (partial_product w 0).mono (show 5*w ≤ 16*(w+1)^2*(0+1) by nlinarith)
  | succ s ih =>
    simp only [BitVec.mulRec_succ_eq]
    exact ((add w).comp (ih.pair (partial_product w (s+1)))).mono (by nlinarith)

theorem mul (w : ℕ) :
    HasCost (fun z : BitVec w × BitVec w => z.1 * z.2) (16 * (w+1)^3) := by
  simpa only [← BitVec.mul_eq_mulRec, show 16*(w+1)^2*(w+1) = 16*(w+1)^3 by
    rw [pow_succ _ 2, mul_assoc]] using partial_mul w w

end FourierSchur.BitArithmetic

end

-- Matrix Circuit
section

/-!
# Lemma 8.2. Boolean circuits for the integer block recursion

The recursive circuit has one copy of each of the R child products. Selection of
matrix entries uses wires. All arithmetic, including the final rescaling, is on
the same word width. The arithmetic hypotheses are instantiated in IntegerGates.
-/
set_option autoImplicit false
namespace FourierSchur.MatrixCircuit

open FourierSchur.Rank FourierSchur.ModularProduct FourierSchur.BitCircuit

structure Arithmetic (w K : ℕ) : Prop where
  pos : 1 ≤ K
  add : HasCost (fun z : BitVec w × BitVec w => z.1 + z.2) K
  mul : HasCost (fun z : BitVec w × BitVec w => z.1 * z.2) K

variable {A I : Type} [Encoding A] {s w n p K R v d : ℕ}

theorem sum_cost (h : Arithmetic w K) (f : I → A → BitVec w)
    (hf : ∀ i, HasCost (f i) s) (S : Finset I) :
    HasCost (fun x => ∑ i ∈ S, f i x) (2 + S.card*(s+K)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using HasCost.const A (0 : BitVec w)
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    exact (h.add.comp ((hf i).pair ih)).mono (by apply le_of_eq; ring)

theorem linear_cost [Fintype I] (h : Arithmetic w K) (a : I → ℤ) (f : I → A → BitVec w)
    (hf : ∀ i, HasCost (f i) 0) :
    HasCost (fun x => linear a (fun i => f i x)) ((2 + 4*Fintype.card I)*K) := by
  let u := fun i => (a i : BitVec w)
  have hu (i : I) := h.mul.comp ((HasCost.const A (u i)).pair (hf i))
  have H := sum_cost h (fun i x => u i*f i x) hu Finset.univ
  refine H.mono ?_
  rw [Finset.card_univ]
  have hk := h.pos
  nlinarith [Nat.mul_le_mul_left (Fintype.card I) hk]

theorem table (f : A → Words n w) (hf : ∀ i j, HasCost (fun x => f x i j) s) :
    HasCost f (n^2 * s) := by
  have hh (i : Fin n) : HasCost (fun x => f x i) (Fintype.card (Fin n)*s) :=
    HasCost.tabulate (f := fun j x => f x i j) (hf i)
  exact (HasCost.tabulate (f := fun i x => f x i) hh).mono (by simp [pow_two, mul_assoc])

theorem block_cost (h : Arithmetic w K) (a : ZMat v) (k : ℕ) :
    HasCost (block (k:=k) (w:=w) a) ((v^k)^2*((2+4*v^2)*K)) := by
  refine table _ fun i j => ?_
  let e := indexEquiv v k
  refine (linear_cost h (fun u : Fin v × Fin v => a u.1 u.2)
    (fun u (X : Words (v^(k+1)) w) => X (e (u.1,i)) (e (u.2,j)))
    (fun u => ((HasCost.id _).get _).get _)).mono ?_
  simp [pow_two]

theorem merge_cost (h : Arithmetic w K) (c : Fin R → ZMat v) (k : ℕ) :
    HasCost (merge (k:=k) (w:=w) c) ((v^(k+1))^2*((2+4*R)*K)) := by
  refine table _ fun i j => ?_
  let e := indexEquiv v k
  refine (linear_cost h (fun r => c r (e.symm i).1 (e.symm j).1)
    (fun r (P : Fin R → Words (v^k) w) => P r (e.symm i).2 (e.symm j).2)
    (fun r => (((HasCost.id _).get r).get _).get _)).mono ?_
  simp

def extra (v R : ℕ) : ℕ := R * (2*(2+4*v^2)) + v^2*(2+4*R)

theorem recursive_cost (h : Arithmetic w K) (a b c : Fin R → ZMat v) (k : ℕ) :
    HasCost (recursive a b c w k) (arithmetic v R (extra v R) k*K) := by
  induction k with
  | zero =>
    rw [arithmetic, one_mul]
    have hc : HasCost (fun x : Inputs (v^0) w => fun i j => x.1 i j * x.2 i j)
        ((v^0)^2*K) := by
      refine table _ fun i j => ?_
      simpa only [Nat.zero_add] using h.mul.comp
        ((((HasCost.fst (Words (v^0) w) (Words (v^0) w)).get i).get j).pair
          (((HasCost.snd _ _).get i).get j))
    have he : recursive a b c w 0 =
        fun x : Inputs (v^0) w => fun i j => x.1 i j * x.2 i j := by
      funext x
      rw [recursive]
    rw [he]
    exact hc.mono (by simp)
  | succ k ih =>
    let f := fun r (x : Inputs (v^(k+1)) w) =>
      recursive a b c w k (block (a r) x.1, block (b r) x.2)
    have he : recursive a b c w (k+1) =
        fun x => merge c (fun r => f r x) := by
      funext x
      rw [recursive]
    rw [he]
    refine ((merge_cost h c k).comp (HasCost.tabulate (f:=f) (fun r => ih.comp
      (((block_cost h (a r) k).comp (HasCost.fst _ _)).pair
       ((block_cost h (b r) k).comp (HasCost.snd _ _)))))).mono ?_
    rw [Fintype.card_fin, arithmetic, pow_succ v k, pow_right_comm v 2 k]
    unfold extra
    apply le_of_eq
    ring

theorem extend_cost (hp : 1 ≤ p) (n N w : ℕ) :
    HasCost (extend (n:=n) (p:=p) N w) (N^2*2) := by
  refine table _ fun i j => ?_
  by_cases hij : i.val < n ∧ j.val < n
  · simp only [extend, dif_pos hij]
    exact (((((HasCost.id (Words n p)).get _).get _).signExtend hp)).mono (by decide)
  · simp only [extend, dif_neg hij]
    exact HasCost.const (Words n p) _

theorem scaled_cost (h : Arithmetic w K) (hv : 2 ≤ v) (hp : 1 ≤ p)
    (a b c : Fin R → ZMat v) (n : ℕ) :
    HasCost (scaled (n:=n) (p:=p) hv a b c w)
      (4*(v^Nat.clog v n)^2 + arithmetic v R (extra v R) (Nat.clog v n)*K) := by
  let k := Nat.clog v n
  let emb := Fin.castLE (Nat.le_pow_clog hv n)
  have hc : HasCost (fun P : Words (v^k) w => fun i j => P (emb i) (emb j)) (n^2*0) :=
    table _ (fun i j => ((HasCost.id _).get (emb i)).get (emb j))
  have he := extend_cost hp n (v^k) w
  refine (hc.comp ((recursive_cost h a b c k).comp
    ((he.comp (HasCost.fst _ _)).pair (he.comp (HasCost.snd _ _))))).mono ?_
  dsimp [k]
  apply le_of_eq
  ring

theorem square_le_arithmetic (hr : v^2 ≤ R) (c k : ℕ) :
    (v^k)^2 ≤ arithmetic v R c k := by
  induction k with
  | zero => simp [arithmetic]
  | succ k ih =>
    rw [pow_succ v k, mul_pow, mul_comm, arithmetic]
    exact (Nat.mul_le_mul hr ih).trans (Nat.le_add_right ..)

def fullWidth (v d n p : ℕ) : ℕ := outWidth n p + d * Nat.clog v n

theorem product_cost (h : Arithmetic (fullWidth v d n p) K)
    (hv : 2 ≤ v) (hp : 1 ≤ p) (hr : v^2 ≤ R) (hd : 0 < d)
    {a b c : Fin R → ZMat v} (hid : ZIdentity d a b c) :
    HasCost (product (n:=n) (p:=p))
      (8 * arithmetic v R (extra v R) (Nat.clog v n) * K) := by
  let k := Nat.clog v n
  let W := outWidth n p + d * k
  change Arithmetic W K at h
  obtain ⟨u,s,hs,hu⟩ := OddDivision.recover hd k (outWidth n p)
  let finalize := fun P : Words n W => fun i j =>
    BitVec.extractLsb' s (outWidth n p) (u * P i j)
  have hf : HasCost finalize (n^2*(2+K)) := by
    refine table _ fun i j => ?_
    exact (h.mul.comp ((HasCost.const (Words n W) u).pair
        (((HasCost.id (Words n W)).get i).get j))).extract hs
  have he : product (n:=n) (p:=p) = fun x => finalize (scaled hv a b c W x) := by
    funext x i j
    dsimp only [finalize]
    rw [scaled_correct hid]
    exact (hu _).symm
  rw [he]
  refine (hf.comp (scaled_cost h hv hp a b c n)).mono ?_
  have hA := square_le_arithmetic hr (extra v R) k
  have hB := (Nat.pow_le_pow_left (Nat.le_pow_clog hv n) 2).trans hA
  have hC := Nat.mul_le_mul_right (2+K) hB
  have hD := Nat.mul_le_mul_left (arithmetic v R (extra v R) k) h.pos
  dsimp only [k] at hA hC hD
  nlinarith

theorem width_bound (hv : 2 ≤ v) (hp : 1 ≤ p) (d n : ℕ) :
    fullWidth v d n p + 1 ≤ (5+d)*(p+Nat.clog 2 n) := by
  have hh : Nat.clog v n ≤ Nat.clog 2 n := Nat.clog_anti_left (by decide : 1 < 2) hv
  unfold fullWidth outWidth
  nlinarith [Nat.mul_le_mul_left d hh]

end FourierSchur.MatrixCircuit

end

-- Small Batch
section

/-! # Lemma A.7. Shared clean workspace for batches of Boolean computations

Each step may read the full input at arbitrary addresses. Temporary storage
is shared by all components of a batch. Composing stages computes an
intermediate register, uses it once, then clears that register by XOR.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.SmallBatch
open Model NandCompiler BitCircuit
variable {A B C : Type} [Encoding A] [Encoding B] [Encoding C]
  {G H t u s r m D E F : ℕ} {f : A → B} {g : B → C}

/-- A clean implementation at arbitrary wire addresses. The input only
needs to be encoded and can be read repeatedly. All other addresses,
including work, are required to agree with the initial basis state. -/
def Realizes (f : A → B) (t G : ℕ) : Prop :=
  ∀ ⦃w : ℕ⦄ (a : Wires (width A) w) (b : Wires (width B) w) (h : Wires t w),
    Function.Injective b → Function.Injective h → Apart a b → Apart a h → Apart b h →
    ∃ c : Circuit w, c.length ≤ G ∧
      ∀ (x : A) (v : Bits w), v ∘ a = code x → ZeroOn h v →
        ∃ y, run c (ket v) = ket y ∧
          (∀ i, y (b i) = (v (b i) ^^ code (f x) i)) ∧ Frame b v y

theorem of_cost (hf : HasCost f D) : Realizes f (16*D) (192*D+width B) := by
  intro w a b h hb hh hab hah hbh
  obtain ⟨k,hk,p,hp⟩ := hf
  obtain ⟨n,hn,q,hq⟩ := FanInTwo.lower p
  have hs : n ≤ 16*D := by omega
  obtain ⟨c,hc,ec⟩ := Bennett.compile_at q a b (h ∘ Fin.castLE hs) hb
    (hh.comp (Fin.castLE_injective hs)) hab (fun i j => hah i _) (fun i j => hbh i _)
  refine ⟨c,by omega,?_⟩
  intro x v hv hz
  obtain ⟨y,ey,eq,fr⟩ := ec v (fun i => hz _)
  refine ⟨y,ey,fun i => ?_,fr⟩
  rw [eq,hv,hq,hp]

theorem Realizes.pad (hf : Realizes f t G) (ht : t ≤ u) : Realizes f u G := by
  intro w a b h hb hh hab hah hbh
  obtain ⟨c,hc,ec⟩ := hf a b (h ∘ Fin.castLE ht) hb
    (hh.comp (Fin.castLE_injective ht)) hab (fun i j => hah i _) (fun i j => hbh i _)
  exact ⟨c,hc,fun x v hv hz => ec x v hv (fun i => hz _)⟩

theorem Realizes.compose (hf : Realizes f t G) (hg : Realizes g t H) :
    Realizes (fun x => g (f x)) (width B + t) (2*G+H) := by
  intro w a b h hb hh hab hah hbh
  let z := h ∘ left (width B) t
  let d := h ∘ right (width B) t
  have hz : Function.Injective z := hh.comp (left_inj _ _)
  have hd : Function.Injective d := hh.comp (right_inj _ _)
  have haz : Apart a z := fun i j => hah i _
  have had : Apart a d := fun i j => hah i _
  have hbz : Apart b z := fun i j => hbh i _
  have hbd : Apart b d := fun i j => hbh i _
  have hzd : Apart z d := fun i j => hh.ne (separate (width B) t i j)
  obtain ⟨c,hc,ec⟩ := hf a z d hz hd haz had hzd
  obtain ⟨p,hp,ep⟩ := hg z b d hb hd hbz.symm hzd hbd
  refine ⟨c++p++c,by simp only [List.length_append]; omega,?_⟩
  intro x v hv h₀
  have hu : ZeroOn d v := fun _ => h₀ _
  obtain ⟨y,ey,ty,fy⟩ := ec x v hv hu
  have vy : y ∘ z = code (f x) := by
    funext j
    have ht : v (z j) = false := h₀ _
    simp only [Function.comp_apply,ty,ht,Bool.false_xor]
  obtain ⟨w',ew,tw,fw⟩ := ep _ y vy (fy.zero hzd.symm hu)
  have hw : w' ∘ a = code x := (fw.read hab).trans ((fy.read haz).trans hv)
  obtain ⟨u',eu,tu,fu⟩ := ec _ w' hw (fw.zero hbd.symm (fy.zero hzd.symm hu))
  refine ⟨u',by rw [run_append,run_append,ey,ew,eu],?_,?_⟩
  · intro j
    rw [fu _ (fun l => hbz.symm l j),tw,fy _ (fun l => hbz.symm l j)]
  · intro k hk
    by_cases hz' : ∃ j, z j = k
    · obtain ⟨j,rfl⟩ := hz'
      rw [tu,fw _ hk,ty]
      cases v (z j) <;> cases code (f x) j <;> rfl
    · push Not at hz'
      rw [fu _ hz',fw _ hk,fy _ hz']

theorem Realizes.comp (hf : Realizes f t G) (hg : Realizes g u H) :
    Realizes (fun x => g (f x)) (width B + (t+u)) (2*G+H) :=
  Realizes.compose (Realizes.pad hf (Nat.le_add_right t u)) (Realizes.pad hg (Nat.le_add_left u t))

/-- Share the scratch bank among all outputs. A component may use only its
own destination wires, which are disjoint by the function encoding. -/
theorem batch {f : Fin s → A → B} (hf : ∀ i, Realizes (f i) t G) :
    Realizes (fun x i => f i x) t (s*G) := by
  intro w a b h hb hh hab hah hbh
  let loc' := loc (Fin s) (width B)
  let line := fun i j => b (loc' (i,j))
  have hi (i) : Function.Injective (line i) := by
    intro p q he
    exact congrArg Prod.snd (loc'.injective (hb he))
  have dis {i j} (hij : i ≠ j) : Apart (line i) (line j) :=
    fun k l he => hij (congrArg Prod.fst (loc'.injective (hb he)))
  have aux (S : Finset (Fin s)) : ∃ c : Circuit w, c.length ≤ S.card*G ∧
      ∀ (x : A) (v : Bits w), v ∘ a = code x → ZeroOn h v →
        ∃ y, run c (ket v) = ket y ∧
          (∀ i j, y (line i j) =
            if i ∈ S then v (line i j) ^^ code (f i x) j else v (line i j)) ∧ Frame b v y := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[],by simp,fun _ v _ _ => ⟨v,rfl,by simp,fun _ _ => rfl⟩⟩
    | @insert i S hiS ih =>
      obtain ⟨c,hc,ec⟩ := ih
      have hai : Apart a (line i) := fun j l => hab j _
      have hih : Apart (line i) h := fun j l => hbh _ l
      obtain ⟨p,hp,ep⟩ := hf i a (line i) h (hi i) hh hai hah hih
      refine ⟨c++p,?_,?_⟩
      · rw [List.length_append,Finset.card_insert_of_notMem hiS,Nat.succ_mul]
        omega
      intro x v hv hv₀
      obtain ⟨y,ey,ty,fy⟩ := ec x v hv hv₀
      obtain ⟨u',eu,tu,fu⟩ := ep x y ((fy.read hab).trans hv) (fy.zero hbh.symm hv₀)
      refine ⟨u',by rw [run_append,ey,eu],?_,?_⟩
      · intro j k
        by_cases hji : j=i
        · subst j
          rw [tu,ty]
          simp [hiS]
        · rw [fu _ (fun l => dis (Ne.symm hji) l k),ty]
          simp [hji]
      · intro k hk
        exact (fu k (fun j => hk _)).trans (fy k hk)
  obtain ⟨c,hc,ec⟩ := aux Finset.univ
  refine ⟨c,by simpa using hc,?_⟩
  intro x v hv hz
  obtain ⟨y,ey,ty,fy⟩ := ec x v hv hz
  refine ⟨y,ey,?_,fy⟩
  intro j
  obtain ⟨⟨i,k⟩,rfl⟩ := loc'.surjective j
  rw [show code (fun i => f i x) (loc' (i,k)) = code (f i x) k from code_loc _ i k]
  simpa only [Finset.mem_univ,if_true] using ty i k

/-- The actual register layout is input, XOR target, clean scratch. -/
theorem Realizes.clean (hf : Realizes f t G) :
    ∃ c : Circuit (width A + width B + t), c.length ≤ G ∧
      ∀ (x : A) (y : Bits (width B)),
        run c (ket (join (join (code x) y) (zeros t))) =
          ket (join (join (code x) (fun i => y i ^^ code (f x) i)) (zeros t)) := by
  let n := width A
  let m := width B
  let a := left (n+m) t ∘ left n m
  let b := left (n+m) t ∘ right n m
  let h := right (n+m) t
  have hb : Function.Injective b := (left_inj _ _).comp (right_inj _ _)
  have hab : Apart a b := fun i j => (left_inj _ _).ne (separate _ _ i j)
  have hah : Apart a h := fun _ _ => separate _ _ _ _
  have hbh : Apart b h := fun _ _ => separate _ _ _ _
  obtain ⟨c,hc,ec⟩ := hf a b h hb (right_inj _ _) hab hah hbh
  refine ⟨c,hc,?_⟩
  intro x y
  let v := join (join (code x) y) (zeros t)
  have hv : v ∘ a = code x := funext (fun i =>
    (join_left (join (code x) y) (zeros t) (left n m i)).trans (join_left _ _ i))
  have hz : ZeroOn h v := fun i => join_right _ _ _
  obtain ⟨u',eu,tu,fu⟩ := ec x v hv hz
  change run c (ket v) = _
  rw [eu]
  apply congrArg ket
  apply bits_ext
  · intro i
    rw [join_left]
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n+m)).surjective i
    cases j with
    | inl j =>
      change u' (a j) = join (code x) _ (left n m j)
      rw [join_left]
      exact congrFun ((fu.read hab).trans hv) j
    | inr j =>
      change u' (b j) = join (code x) _ (right n m j)
      rw [tu,join_right]
      have e : v (b j) = y j :=
        (join_left (join (code x) y) (zeros t) (right n m j)).trans (join_right _ _ j)
      rw [e]
  · intro i
    rw [join_right]
    exact fu.zero hbh.symm hz i

def work (s r m D E F : ℕ) := s + r*m + 16*(D+E+F)

def cost (s r m D E F : ℕ) := 4*s*r*(192*D+m)+2*s*(192*E+1)+192*F+1

variable (f₀ : Fin s → Fin r → A → (Fin m → Bool))
  (g₀ : Fin s → (Fin r → Fin m → Bool) → Bool)
  (h₀ : (Fin s → Bool) → Bool)
  (hf : ∀ i j, HasCost (f₀ i j) D)
  (hg : ∀ i, HasCost (g₀ i) E)
  (hh : HasCost h₀ F)

include hf hg hh in
theorem realizes : Realizes (fun x => h₀ (fun i => g₀ i (fun j => f₀ i j x)))
    (work s r m D E F) (cost s r m D E F) := by
  have H₀ := Realizes.comp (batch (fun i => Realizes.comp
    (batch (fun j => of_cost (hf i j))) (of_cost (hg i)))) (of_cost hh)
  simp only [width_function,show width Bool = 1 from rfl,Fintype.card_fin,Nat.mul_one] at H₀
  convert H₀ using 1
  · unfold work
    ring
  · unfold cost
    ring

include hf hg hh in
theorem xor : ∃ c : Circuit (width A + 1 + work s r m D E F),
    c.length ≤ cost s r m D E F ∧
      ∀ (x : A) (y : Bits 1),
        run c (ket (join (join (code x) y) (zeros (work s r m D E F)))) =
          ket (join (join (code x) (fun i => y i ^^ h₀ (fun i => g₀ i (fun j => f₀ i j x))))
            (zeros (work s r m D E F))) :=
  Realizes.clean (realizes f₀ g₀ h₀ hf hg hh)

end FourierSchur.SmallBatch

end
end

-- C Build Blank Interval
section

/-! Whole-site principal intervals of a system with identity blanks.
Contiguous placement of the occupied sites also preserves bandwidth. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildBlank
open Interpolation CFourRoute Matrix Finset
variable {m n : ℕ}

open CTwoSystem

variable {ι : Type} [DecidableEq ι] (e : Fin m → Fin n)
    (M : Matrix (Fin m × ι) (Fin m × ι) ℝ)

theorem blank_entry (i j : Fin n × ι)
    (h : i.1 ∉ Set.range e ∨ j.1 ∉ Set.range e) :
    enlarged e M i j = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    have hi := h.elim id id
    have hit : locate e i.1 = none := dif_neg hi
    simp [enlarged,hit]
  rw [if_neg hij]
  rcases h with hi|hj
  · have hit : locate e i.1 = none := dif_neg hi
    cases h' : locate e j.1 <;> simp [enlarged,hit,h',hij]
  · have hit : locate e j.1 = none := dif_neg hj
    cases h' : locate e i.1 <;> simp [enlarged,hit,h',hij]

theorem active_entry (he : Function.Injective e) (i j : Fin m) (u v : ι) :
    enlarged e M (e i,u) (e j,v) = M (i,u) (j,v) := by
  simp [enlarged,locate_hit e he]

def Tridiagonal (M : Matrix (Fin m × ι) (Fin m × ι) ℝ) : Prop :=
  ∀ i j : Fin m × ι, i.1.val+1 < j.1.val ∨ j.1.val+1 < i.1.val → M i j = 0

theorem padded_tridiagonal (he : Function.Injective e) (h : Tridiagonal M)
    {s : ℕ} (hc : ∀ i, (e i).val = s+i.val) : Tridiagonal (enlarged e M) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ hij
  have hn : (i,u) ≠ (j,v) := by
    rintro heq
    obtain rfl := (Prod.mk.inj heq).1
    simp at hij
  by_cases hi : i ∈ Set.range e
  · by_cases hj : j ∈ Set.range e
    · obtain ⟨a,rfl⟩ := hi
      obtain ⟨b,rfl⟩ := hj
      rw [active_entry e M he]
      apply h
      simp only [hc] at hij
      simp only
      omega
    · rw [blank_entry e M _ _ (Or.inr hj),if_neg hn]
  · rw [blank_entry e M _ _ (Or.inl hi),if_neg hn]

variable [Fintype ι] {B : ℝ}

theorem padded_interval (he : StrictMono e) (hB : 1 ≤ B)
    (h : ∀ I, Interval I → Bounds (restrict M I) B)
    (J : Finset (Fin n)) (hJ : Interval J) :
    Bounds (restrict (enlarged e M) J) B := by
  have hd := pad_bounds hB (h _ (active_interval e he hJ)) (↥(blanks e J) × ι)
  have hh := padded_restrict e he.injective M J
  obtain ⟨hu,hi⟩ := unlayout _ hh hd.1
  exact ⟨hu,unbound _ hh hd.2.1,unbound _ hi hd.2.2⟩

theorem padded_inverse (he : StrictMono e)
    (J : Finset (Fin n)) (h : IsUnit (restrict M (active e J)).det) :
    ((restrict (enlarged e M) J)⁻¹).submatrix (paddedLayout e he.injective J ι)
      (paddedLayout e he.injective J ι) =
        pad (restrict M (active e J))⁻¹ (↥(blanks e J) × ι) := by
  have hi := pad_inverse h (↥(blanks e J) × ι)
  have hd := unlayout _ (padded_restrict e he.injective M J) (isUnit_det_of_right_inverse hi)
  exact hd.2.trans (inv_eq_right_inv hi)

def original (A : Band m ι) (p : Bits m) (U : Finset (Fin m)) :
    Matrix (Fin m × ι) (Fin m × ι) ℝ :=
  Matrix.of fun x y => entry A p U x.1 y.1 x.2 y.2

omit [DecidableEq ι] [Fintype ι] in
theorem original_tri (A : Band m ι) (p : Bits m) (U : Finset (Fin m)) :
    Tridiagonal (original A p U) := by
  intro i j hij
  have he : i.1 ≠ j.1 := by omega
  simp only [original,of_apply,entry,if_neg he,
    if_neg (show j.1.val+1 ≠ i.1.val by omega),
    if_neg (show i.1.val+1 ≠ j.1.val by omega),Matrix.zero_apply]

theorem blank_band (A : Band m ι) (he : StrictMono e)
    (p : Bits m) (U : Finset (Fin m)) {L : ℕ}
    (h : ∀ I, Interval I → Bounds (full A p U I) (scale L))
    (J : Finset (Fin n)) (hJ : Interval J) :
    Bounds (restrict (enlarged e (original A p U)) J) (scale L) :=
  padded_interval e (original A p U) he (B := scale L) (by unfold scale; exact one_le_pow₀ (by norm_num)) h J hJ

end FourierSchur.CBuildBlank

end
end

-- C Build Blank Layout
section

/-! Restricting the global band to any interval is the direct sum
of the systems of its intersections with each occupied list. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildBlank
open Interpolation CFourRoute Matrix Finset
variable {m n : ℕ}
open COneLaw CTwoSystem
variable {ι : Type} (s : Lists m n)

abbrev Local (J : Finset (Fin m)) (ι : Type) (b : Fin s.count) := ↥(cut s J b) × ι

def place (J : Finset (Fin m)) (x : Σ b, Local s J ι b) : J × ι :=
  (⟨s.ix ⟨x.1,x.2.1.val⟩,(cut_mem s J _ _).mp x.2.1.property⟩,x.2.2)

theorem place_bijective (J : Finset (Fin m)) :
    Function.Bijective (place (ι := ι) s J) := by
  constructor
  · rintro ⟨b,i,u⟩ ⟨c,j,v⟩ h
    have he : s.ix ⟨b,i.val⟩ = s.ix ⟨c,j.val⟩ := congrArg (fun x => x.1.val) h
    have hb : b = c := congrArg Sigma.fst (s.ix.injective he)
    subst c
    have hi : i = j := Subtype.ext ((s.ix_mono b).injective he)
    have hu : u = v := congrArg Prod.snd h
    subst j v
    rfl
  · rintro ⟨⟨i,hi⟩,u⟩
    obtain ⟨⟨b,j⟩,rfl⟩ := s.ix.surjective i
    exact ⟨⟨b,⟨j,(cut_mem s J b j).mpr hi⟩,u⟩,rfl⟩

def layout (J : Finset (Fin m)) (ι : Type) : (Σ b, Local s J ι b) ≃ J × ι :=
  Equiv.ofBijective (place s J) (place_bijective s J)

variable (A : Bands s ι) (p : Bits m) (U J : Finset (Fin m))

def segment (b : Fin s.count) : Matrix (Local s J ι b) (Local s J ι b) ℝ :=
  full (A b) (s.read p b) (cut s U b) (cut s J b)

theorem direct_sum :
    (full (fuse s A) p U J).submatrix (layout s J ι) (layout s J ι) =
      blockDiagonal' (segment s A p U J) := by
  ext x y
  rcases x with ⟨b,i,u⟩
  rcases y with ⟨c,j,v⟩
  by_cases h : b = c
  · subst c
    rw [blockDiagonal'_apply_eq]
    exact congrArg (fun T : Block ι => T u v) (entry_same s A p U b i.val j.val)
  · rw [blockDiagonal'_apply_ne _ _ _ h]
    exact congrArg (fun T : Block ι => T u v) (entry_diff s A p U h i.val j.val)

end FourierSchur.CBuildBlank

end
end

-- C Four
section

/-! C.4. Interval systems on whole sites, with arbitrary auxiliary right
sides and a uniform bound 2^(7500 L²). -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFour
open Interpolation CFourKernel CFourPrincipal CFourPolynomial CFourNumeric Matrix Finset
open CFourCoeff CFourSlots CFourRoute CFourBlocks CFourSystem CFourTransfer
variable {m L : ℕ}

abbrev Vars (J : Finset (Fin m)) (L : ℕ) := J ⊕ Out J ⊕ Memory J L

def width (L : ℕ) := 3 + 2 * ((L+1)*3+1) * (degree L+1)

theorem variable_count (J : Finset (Fin m)) : Fintype.card (Vars J L) = J.card * width L := by
  simp [Vars,Out,Memory,State,Code,Deg,width]
  ring

variable (A : Sites m L) (J : Finset (Fin m))

theorem card_bound (hN : 32 ≤ size L) (hm : 2*(m:ℝ) ≤ size L) :
    (Fintype.card (Vars J L) : ℝ) ≤ budget L := by
  let N := size L
  have hn : 32 ≤ N := hN
  have hL : (L:ℝ)+1 ≤ N := by
    unfold N size
    exact_mod_cast (show L+1 ≤ 2^L from Nat.lt_two_pow_self)
  have hk : (J.card:ℝ) ≤ N := by
    rw [← Fintype.card_coe]
    exact card_le (by unfold N; linarith) _
  have hD : (degree L:ℝ)+1 ≤ N^3 := by simpa using degree_le hn
  have hx : 2 * (((L:ℝ)+1)*3+1) ≤ N^2 := by nlinarith
  have hy : 3 + 2 * (((L:ℝ)+1)*3+1)*((degree L:ℝ)+1) ≤ N^6 := by
    have h₁ := mul_le_mul hx hD (by positivity) (sq_nonneg _)
    rw [← pow_add] at h₁
    have h₂ : 1 ≤ N^5 := one_le_pow₀ (by linarith)
    rw [pow_succ N 5]
    nlinarith
  rw [variable_count,width]
  push_cast
  apply (mul_le_mul hk hy (by positivity) (by linarith)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ (one_size _) (by have := L_pos hN; omega)

def matrix (p : Bits m) (U : Finset (Fin m)) : Matrix (Vars J L) (Vars J L) ℝ :=
  system J (collect A J) (inject A J) (direct A J) (Z (plan A (Deg L)) J) p U

theorem collect_bound : Bound (budget L) 1 (collect A J) := by
  intro i t
  simp only [collect,CFourTransfer.read,of_apply,pow_one]
  split_ifs
  · exact coeff_bound A i.1.val i.2 t.2.1 (j := rep A t.2.1 i.1.val t.2.2.1) (by assumption) t.2.2.2
  all_goals rw [abs_zero]; linarith [budget_two A.large]

theorem inject_bound : Bound (budget L) 1 (inject A J) := by
  intro i j
  simp only [inject,of_apply,pow_one]
  split
  · exact power_budget A _ _ _
  rw [abs_zero]
  linarith [budget_two A.large]

theorem direct_bound : Bound (budget L) 1 (direct A J) := by
  intro i j
  simp only [direct,of_apply,pow_one]
  split
  · exact diag_bound A _ _
  rw [abs_zero]
  linarith [budget_two A.large]

theorem R_bound : Bound (budget L) 1 (R (plan A (Deg L)) J) := by
  intro i j
  simp only [R,of_apply,pow_one]
  split <;> norm_num <;> linarith [budget_two A.large]

theorem P_bound : Bound (budget L) 1 (P (plan A (Deg L)) J) := by
  intro i j
  rw [pow_one]
  exact (propagation _ _ _ _).trans (by linarith [budget_two A.large])

theorem fixed_inverse (h : Interval J) :
    Z (plan A (Deg L)) J * P (plan A (Deg L)) J = 1 := by
  exact right_inverse (plan A (Deg L)) h

theorem Z_bound : Bound (budget L) 2 (Z (plan A (Deg L)) J) := by
  intro i j
  have hh : 1 ≤ budget L ^ 2 := one_le_pow₀ (by linarith [budget_two A.large])
  rw [Z,Matrix.sub_apply,Matrix.one_apply,R,of_apply]
  split_ifs <;> norm_num <;> linarith [le_abs_self (budget L),budget_two A.large]

/-- Keeping the two components bundled makes the equality instance used
for determinants and inverses agree with the generic block calculation. -/
def blockDecEq (J : Finset (Fin m)) (Y : Type) [DecidableEq Y] :
    DecidableEq (J ⊕ Out J ⊕ Y) := inferInstance

local instance (J : Finset (Fin m)) (L : ℕ) : DecidableEq (Vars J L) :=
  blockDecEq J (Memory J L)

set_option maxHeartbeats 800000 in
theorem interval_bound (h : Interval J) (p : Bits m) (U : Finset (Fin m)) :
    IsUnit (matrix A J p U).det ∧
    EuclideanLE (matrix A J p U) ((2:ℝ)^(7500*L^2)) ∧
    EuclideanLE (matrix A J p U)⁻¹ ((2:ℝ)^(7500*L^2)) := by
  have hq := budget_two A.large
  have hi := CFourSystem.inverse_bound (Y := Memory J L) J
    (collect A J) (inject A J) (direct A J) (Z (plan A (Deg L)) J) (P (plan A (Deg L)) J)
    (Q := budget L) (N := size L) (F := rounded A) (x := A.x)
    A.geom A.large (by linarith [A.count]) (entry_error A (rounded_error A)) p U
    (fixed_inverse A J h) (response A J) hq (budget_big A.large)
    (card_bound J A.large A.count) (collect_bound A J) (inject_bound A J) (direct_bound A J)
    (Z_bound A J) (P_bound A J)
  rw [← budget_exp L]
  refine ⟨hi.1,hi.2.1,hi.2.2⟩

theorem approximation :
    EuclideanLE (rounded A - E A.x (shiftScale (size L))) (1/size L^80) :=
  CFourNumeric.assembled_error A (rounded_error A)

/-- With zero auxiliary right sides, the lower block equations hold for the exact
moment and output columns. The upper block picks or averages each pair of rows. -/
theorem column_equations (h : Interval J) (p : Bits m) (U : Finset (Fin m)) :
    matrix A J p U *
      fromRows (1 : Matrix J J ℝ) (fromRows (rowsOn J (rounded A))
        (P (plan A (Deg L)) J * inject A J)) =
      fromRows (restricted (selected p U (rounded A)) J) 0 := by
  have he := realizes J (collect A J) (inject A J) (direct A J)
    (Z (plan A (Deg L)) J) (P (plan A (Deg L)) J) (fixed_inverse A J h)
  rw [response] at he
  rw [matrix,system,H,fromBlocks_mul_fromRows,Matrix.zero_mul,zero_add,
    fromCols_mul_fromRows,Matrix.zero_mul,add_zero,choose_mul,Matrix.mul_one,he,neg_add_cancel]

end FourierSchur.CFour

namespace FourierSchur.CFour
open Interpolation CFourKernel CFourPrincipal CFourPolynomial CFourNumeric Matrix Finset
open CFourCoeff CFourSlots CFourRoute CFourBlocks CFourSystem CFourTransfer
variable {m L : ℕ} (A : Sites m L) (J : Finset (Fin m))

def site : Vars J L → Fin m
  | .inl i => i.val
  | .inr (.inl i) => i.1.val
  | .inr (.inr i) => i.1.val

def embed : Vars J L → Vars (univ : Finset (Fin m)) L
  | .inl i => .inl ⟨i.val,mem_univ _⟩
  | .inr (.inl i) => .inr (.inl (⟨i.1.val,mem_univ _⟩,i.2))
  | .inr (.inr i) => .inr (.inr (⟨i.1.val,mem_univ _⟩,i.2))

theorem embed_injective : Function.Injective (embed J (L := L)) := by
  rintro (i|i|i) (j|j|j) <;> simp [embed,Prod.ext_iff]

theorem restriction (p : Bits m) (U : Finset (Fin m)) :
    matrix A J p U = (matrix A univ p U).submatrix (embed J) (embed J) := by
  ext i j
  rcases i with (i|i|i) <;> rcases j with (j|j|j) <;>
    simp [matrix,system,H,aux,embed,submatrix_apply,CFourSystem.choose,direct,collect,inject,
      Z,R,Step,CFourRoute.Path,Matrix.one_apply,Prod.ext_iff]

theorem tridiagonal (p : Bits m) (U : Finset (Fin m)) (i j : Vars J L)
    (h : (site J i).val + 1 < (site J j).val ∨ (site J j).val + 1 < (site J i).val) :
    matrix A J p U i j = 0 := by
  have hn : site J i ≠ site J j := by omega
  have hd (b : Bool) : rank b (site J i) ≠ rank b (site J j) + 1 := by
    cases b <;> simp only [CFourKernel.rank,Bool.false_eq_true,if_false,if_true] <;> omega
  rcases i with (i|i|i) <;> rcases j with (j|j|j) <;>
    simp only [site,ne_eq,Subtype.val_inj] at hn hd <;>
    simp [matrix,system,H,aux,CFourSystem.choose,direct,inject,collect,
      Z,R,Step,Prod.ext_iff,hn,Ne.symm hn,hd]

theorem update (p q : Bits m) (U V : Finset (Fin m)) (k : Fin m)
    (h : ∀ i ≠ k, p i = q i ∧ (i ∈ U ↔ i ∈ V)) (i j : Vars J L)
    (hij : site J i ≠ k ∨ site J j ≠ k) :
    matrix A J p U i j = matrix A J q V i j := by
  rcases i with (i|i|i) <;> rcases j with (j|j|j) <;> try rfl
  exact choose_local J p q U V k h i j hij

end FourierSchur.CFour

end
end

-- Fock Lie
section

/-! # Real degree-four Lie expression in the pulses of (7.4)

The Boolean indices of a pulse record the first or second family, the
position or momentum field, and the phase 1 or i, in that order.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockLie

open FourierSchur.Fock FourierSchur.Oscillator FourierSchur.FockFields
open FourierSchur.FockWords FourierSchur.Collective FourierSchur.FockCoupling

def κ : ℂ := normFactor 1 * 2⁻¹

theorem κ_real : star κ = κ := by
  simp [κ, normFactor_real]

theorem κ_fourth : κ ^ 4 = (64 : ℂ)⁻¹ := by
  rw [κ, mul_pow, show 4 = 2 * 2 from rfl, pow_mul, sq (normFactor 1), normFactor_sq]
  norm_num

section Linear
variable {R I : Type*} [Ring R] [Algebra ℂ R] [Fintype I]

theorem lift_fields (A F Q P : I → I → R)
    (h : ∀ i j, F i j = normFactor 1 • (Q i j - Complex.I • P i j)) :
    J A F = normFactor 1 • (J A Q - Complex.I • J A P) := by
  simp only [J, h, mul_smul_comm, mul_sub, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib]

variable [StarRing R] [StarModule ℂ R]

theorem two_phases (Q P : R) :
    complexPulse (κ • (fieldPulse Complex.I Q + fieldPulse 1 P))
      (κ • (fieldPulse 1 Q - fieldPulse Complex.I P)) =
      normFactor 1 • (Q - Complex.I • P) := by
  rw [complexPulse, smul_comm Complex.I κ, ← smul_add, ← complexPulse, field_to_creation,
    smul_smul, κ, mul_assoc, inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0), mul_one]

end Linear

variable {S : Type*} {g r : ℕ}

def raw (S : Type*) (p : Bool) (e : Entry g r) : Op (Register S g r) :=
  if p then momentumEntry r e else positionEntry r e

/-- The nonzero block after the alphabet basis change in (7.4). -/
def oriented (S : Type*) (a p : Bool) (i j : Letters g r) : Op (Register S g r) :=
  if a then
    lowerBlock walsh (fun k v => raw S p (Sum.inr (k,v) : Entry g r)) i j
  else
    upperBlock (fun u k => raw S p (Sum.inl (u,k) : Entry g r)) i j

def row (a : Bool) (i : Letters g r) : Letters g r ⊕ Letters g r :=
  if a then Sum.inr i else Sum.inl i

def channel (A : FockCoupling.Units S g r) (a p : Bool) : Op (Register S g r) :=
  J (block A (row a) (row (!a))) (oriented S a p)

def pulse (A : FockCoupling.Units S g r) (a p c : Bool) : Op (Register S g r) :=
  fieldPulse (if c then Complex.I else 1) (channel A a p)

def realPart (A : FockCoupling.Units S g r) (a : Bool) : Op (Register S g r) :=
  κ • (pulse A a false true + pulse A a true false)

def imagPart (A : FockCoupling.Units S g r) (a : Bool) : Op (Register S g r) :=
  κ • (pulse A a false false - pulse A a true true)

theorem skew_pulse (A : FockCoupling.Units S g r) (a p c : Bool) :
    star (pulse A a p c) = -pulse A a p c :=
  fieldPulse_skew _ _

theorem skew_real (A : FockCoupling.Units S g r) (a : Bool) :
    star (realPart A a) = -realPart A a := by
  rw [realPart, star_smul, κ_real, star_add, skew_pulse, skew_pulse, ← smul_neg]
  congr 1
  abel

theorem skew_imag (A : FockCoupling.Units S g r) (a : Bool) :
    star (imagPart A a) = -imagPart A a := by
  rw [imagPart, star_smul, κ_real, star_sub, skew_pulse, skew_pulse, ← smul_neg]
  congr 1
  abel

theorem upper_fields (S : Type*) (i j : Letters g r) :
    upper S i j = normFactor 1 •
      (oriented S false false i j - Complex.I • oriented S false true i j) := by
  simp only [oriented, Bool.false_eq_true, if_false, if_true, raw, upper, upperBlock]
  split
  · exact (creation_entry _ _).symm
  · simp

theorem lower_fields (S : Type*) (i j : Letters g r) :
    lower S i j = normFactor 1 •
      (oriented S true false i j - Complex.I • oriented S true true i j) := by
  simp only [oriented, Bool.false_eq_true, if_false, if_true, raw, lower, lowerBlock]
  rw [smul_comm Complex.I (walsh _ _), ← smul_sub, smul_comm (normFactor 1) (walsh _ _),
    creation_entry, second]

theorem channel_fields (A : FockCoupling.Units S g r) (a : Bool) :
    J (block A (row a) (row (!a))) (if a then lower S else upper S) =
      complexPulse (realPart A a) (imagPart A a) := by
  change _ = complexPulse
    (κ • (fieldPulse Complex.I (channel A a false) + fieldPulse 1 (channel A a true)))
    (κ • (fieldPulse 1 (channel A a false) - fieldPulse Complex.I (channel A a true)))
  rw [two_phases]
  exact lift_fields _ _ _ _ (by cases a; exact upper_fields S; exact lower_fields S)

theorem generator_fields (A : FockCoupling.Units S g r) :
    generator A = bracket
      (complexPulse (realPart A false) (imagPart A false))
      (complexPulse (realPart A true) (imagPart A true)) := by
  rw [← channel_fields, ← channel_fields]
  rfl

def quartic (A B : FockCoupling.Units S g r) : Op (Register S g r) :=
  bracket
    (bracket (realPart A false) (imagPart A true) + bracket (imagPart A false) (realPart A true))
    (bracket (realPart B false) (realPart B true) - bracket (imagPart B false) (imagPart B true)) -
  bracket
    (bracket (realPart A false) (realPart A true) - bracket (imagPart A false) (imagPart A true))
    (bracket (realPart B false) (imagPart B true) + bracket (imagPart B false) (realPart B true))

theorem degree_four (A B : FockCoupling.Units S g r) :
    (-Complex.I) • interaction A B = quartic A B := by
  rw [interaction, generator_fields, generator_fields]
  exact degree_four_lie (skew_real A false) (skew_imag A false)
    (skew_real A true) (skew_imag A true)
    (skew_real B false) (skew_imag B false)
    (skew_real B true) (skew_imag B true)

end FourierSchur.FockLie

end
end

-- Coset Joint
section

/-! # Joint Fourier image in (2.6), including the sorted output register -/
set_option autoImplicit false
open scoped Classical
open FourierSchur.Tableaux FourierSchur.SchurBasis FourierSchur.Canonical
noncomputable section
namespace FourierSchur.CosetJoint
variable {k d : ℕ}

abbrev Sorted := Coset.Sorted k (Fin d)

def image (x : Word k d → ℂ) (m : Sorted (k:=k) (d:=d)) :=
  Coset.fourier (action (YoungForm.young k)) (Coset.fullJ x m)

def joint (l : SchurLabel k d) (m : Sorted (k:=k) (d:=d)) :=
  if m = μ l.2.1 then Coset.column l.1 (coeff _ (vectors l.1 l.2.1)) l.2.2 else 0

theorem basis_image (l : SchurLabel k d) : image (basis l) = joint l := by
  funext m
  rw [joint]
  split_ifs with h
  · subst m
    exact phase_convention l
  · unfold image basis schurBasis
    rw [extend_other h]
    funext a i j
    simp [Coset.fourier]

def linear : (Word k d → ℂ) →ₗ[ℂ]
    (Sorted (k:=k) (d:=d) → Coset.Spectrum (SYT (k:=k))) where
  toFun := image
  map_add' x y := by
    funext m s i j
    simp [image,Coset.fullJ,Coset.J,Coset.fourier,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    funext m s i j
    simp [image,Coset.fullJ,Coset.J,Coset.fourier,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    ring

theorem superposition (a : SchurLabel k d → ℂ) :
    image (∑ l, a l • basis l) = ∑ l, a l • joint l := by
  change linear (∑ l, a l • basis l) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ =>
    (map_smul linear (a l) (basis l)).trans (congrArg (a l • ·) (basis_image l))

theorem equation_2_6 (x : Word k d → ℂ) :
    image x = ∑ l, transform x l • joint l := by
  simpa only [Canonical.inversion] using superposition (transform x)

end FourierSchur.CosetJoint

end
end

-- Main
section

/-! Instantiation with explicit physical codes and the positive Young convention.
The proof of Main.theorem_1_1 is in FourierSchur.MainResults.Theorem.
This section identifies the physical encodings and their gate bounds. -/
set_option autoImplicit false
open scoped Classical
noncomputable section
open FourierSchur.GateBounds FourierSchur.Tableaux FourierSchur.Recursion
namespace FourierSchur.Main

def data : GateBounds.Data where
  R := YoungForm.young
  V := fun {_ _ _} G => PositiveRefinement.canonical _ G
  F := FourierCode.code
  S := SchurCode.code

variable {n d w : ℕ}

/-- The full paper target in the reciprocal-accuracy convention. -/
def Theorem_1_1 : Prop := ∀ τ : ℝ, Rank.omega < τ → Uniform.statement data τ

theorem schur_valid (x : Word n d → ℂ) :
    (schur data n d).valid (load (SchurCode.code n d).input x)
      (load (SchurCode.code n d).output (Canonical.transform x)) := by
  refine ⟨x,rfl,?_⟩
  exact congrArg (load (SchurCode.code n d).output) (funext (Canonical.coefficients x)).symm

theorem schur_basis (l : SchurLabel n d) :
    (schur data n d).valid (load (SchurCode.code n d).input (Canonical.basis l))
      (load (SchurCode.code n d).output (fun r => if r = l then 1 else 0)) := by
  rw [← show Canonical.transform (Canonical.basis l) =
    (fun r => if r = l then 1 else 0) from funext (Canonical.decode l)]
  exact schur_valid _

theorem qft_valid (x : Images n → ℂ) :
    (full data n).valid (load (FourierCode.code n).input x)
      (load (FourierCode.code n).output (qft YoungForm.young x)) :=
  ⟨x, fun _ h => (h trivial).elim, rfl, rfl⟩

theorem narrow_valid (x : Images n → ℂ)
    (h : ∀ l, w < width l.2.1 → qft YoungForm.young x l = 0) :
    (narrow data n w).valid (load (FourierCode.code n).input x)
      (load (FourierCode.code n).output (qft YoungForm.young x)) :=
  ⟨x, fun l hl => h l (lt_of_not_ge hl), rfl, rfl⟩

theorem short_valid (x : Images n → ℂ)
    (h : ∀ l, w < height l.2.1 → qft YoungForm.young x l = 0) :
    (short data n w).valid (load (FourierCode.code n).input x)
      (load (FourierCode.code n).output (qft YoungForm.young x)) :=
  ⟨x, fun l hl => h l (lt_of_not_ge hl), rfl, rfl⟩

theorem theorem_1_1_of_reductions {τ : ℝ} (hτ : Rank.omega < τ)
    (h : LocalConstruction data τ) : GateTheorem data τ :=
  theorem_1_1_of_local hτ h

theorem instances (h : Theorem_1_1) {τ : ℝ} (hτ : Rank.omega < τ) :
    GateTheorem data τ :=
  Uniform.to_instances (h τ hτ)

theorem numerical_bounds (h : Theorem_1_1) (r : Rank.RankEstimate (9/4))
    {η : ℝ} (hη : 0 < η) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n d w : ℕ, ∀ ε : ℝ,
      2 ≤ n → 2 ≤ d → 1 ≤ w → 0 < ε → ε ≤ 1/10 →
        (full data n).both ((n:ℝ)^(9/8 + η) * (C * Real.log (2*n/ε)^c)) ε ∧
        (narrow data n w).both (weight (1/4+η) n w * (C * Real.log (2*n/ε)^c)) ε ∧
        (short data n w).both (weight (1/4+η) n w * (C * Real.log (2*n/ε)^c)) ε ∧
        (schur data n d).both (((n:ℝ)*bits d + weight (1/4+η) n d) *
          (C * Real.log (2*n/ε)^c)) ε := by
  have hr := Rank.omega_le_nine_quarters r
  obtain ⟨C,c,hC,hc,hb⟩ := instances h (show Rank.omega < 9/4 + η by linarith)
  refine ⟨C,c,hC,hc,?_⟩
  intro n d w ε hn hd hw he he'
  have hs := hb n d w ε hn hd hw he he'
  unfold Bounds at hs
  rw [show (9:ℝ)/4 + η - 2 = 1/4+η by ring] at hs
  refine ⟨?_,hs.2⟩
  obtain ⟨a,U,hU,hu⟩ := hs.1
  refine ⟨a,U,hU.trans ?_,hu⟩
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log (2*n/ε) :=
    Real.log_nonneg ((le_div_iff₀ he).mpr (by linarith))
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith)
    (by linarith)) (by positivity)

theorem fixed_dimension (h : Theorem_1_1) (d : ℕ) (hd : 2 ≤ d) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, ∀ ε : ℝ,
      2 ≤ n → 0 < ε → ε ≤ 1/10 →
        (schur data n d).both ((n:ℝ) * (C * Real.log (2*n/ε)^c)) ε := by
  obtain ⟨C,c,hC,hc,hb⟩ := instances h (show Rank.omega < 4 by linarith [Rank.omega_le_three])
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  refine ⟨((bits d:ℝ) + (d:ℝ)^(2:ℝ)) * C,c,by positivity,hc,?_⟩
  intro n ε hn he he'
  obtain ⟨a,U,hU,hu⟩ := (hb n d 1 ε hn hd le_rfl he he').2.2.2
  refine ⟨a,U,hU.trans ?_,hu⟩
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log (2*n/ε) :=
    Real.log_nonneg ((le_div_iff₀ he).mpr (by linarith))
  unfold weight
  rw [show (4:ℝ)-2=2 by norm_num]
  have hh := Real.rpow_le_rpow (radius_nonneg n d)
    (show radius n d ≤ (d:ℝ) from min_le_left _ _) (show (0:ℝ) ≤ 2 by norm_num)
  exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hh (show 0 ≤ (n:ℝ) by positivity)))
    (show 0 ≤ C * Real.log (2*n/ε)^c by positivity)).trans_eq (by ring)

end FourierSchur.Main

end
end

-- Physical
section

/-! # The Schur basis change on the two physical support subspaces

The forward and reverse graphs are characterized on arbitrary superpositions.
No circuit synthesis assumption enters these identities. -/
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
open FourierSchur.Tableaux FourierSchur.Model FourierSchur.GateBounds
open FourierSchur.SchurCode
namespace FourierSchur.Physical

section General
variable {A : Type} {b : ℕ} (e : A ↪ Bits b)

def support : Submodule ℂ (Space b) where
  carrier := {x | ∀ j, j ∉ Set.range e → x j = 0}
  zero_mem' := by intro j _; simp
  add_mem' := by
    intro x y hx hy j hj
    simp only [PiLp.add_apply, hx j hj, hy j hj, zero_add]
  smul_mem' := by
    intro c x hx j hj
    simp only [PiLp.smul_apply, hx j hj, smul_zero]

def read (x : Space b) : A → ℂ := fun i => x (e i)

variable [Fintype A]

theorem read_load (x : A → ℂ) : read e (load e x) = x :=
  funext (load_on_code e x)

theorem load_mem (x : A → ℂ) : load e x ∈ support e :=
  fun _ hj => load_off_code e x hj

theorem load_read {x : Space b} (hx : x ∈ support e) : load e (read e x) = x := by
  apply PiLp.ext
  intro j
  by_cases h : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    exact load_on_code e _ i
  · exact (load_off_code e _ h).trans (hx j h).symm

theorem mem_iff {x : Space b} : x ∈ support e ↔ ∃! ψ, load e ψ = x := by
  constructor
  · intro hx
    refine ⟨read e x, load_read e hx, ?_⟩
    intro y hy
    rw [← hy, read_load]
  · rintro ⟨y, rfl, _⟩
    exact load_mem e y

theorem load_inner (x y : A → ℂ) : ⟪load e x, load e y⟫_ℂ = Coset.ip x y := by
  change ⟪∑ i, EuclideanSpace.single (e i) (x i), load e y⟫_ℂ = _
  rw [sum_inner]
  simp only [EuclideanSpace.inner_single_left, load_on_code, Coset.ip]

theorem load_add (x y : A → ℂ) : load e (x + y) = load e x + load e y := by
  rw [← load_read e ((support e).add_mem (load_mem e x) (load_mem e y))]
  congr 1
  funext i
  simp only [read, PiLp.add_apply, Pi.add_apply, load_on_code]

theorem load_smul (c : ℂ) (x : A → ℂ) : load e (c • x) = c • load e x := by
  rw [← load_read e ((support e).smul_mem c (load_mem e x))]
  congr 1
  funext i
  simp only [read, PiLp.smul_apply, Pi.smul_apply, load_on_code]

end General

variable {n d : ℕ}
abbrev Register (n d : ℕ) := Space (code n d).wires
abbrev Source (n d : ℕ) := support (code n d).input
abbrev Target (n d : ℕ) := support (code n d).output

def undo (y : SchurLabel n d → ℂ) : Word n d → ℂ :=
  ∑ l, y l • Canonical.basis l

theorem undo_transform (x : Word n d → ℂ) : undo (Canonical.transform x) = x :=
  Canonical.inversion x

theorem transform_undo (y : SchurLabel n d → ℂ) : Canonical.transform (undo y) = y := by
  obtain ⟨x,rfl⟩ := Canonical.schur_bijective.2 y
  rw [undo_transform]

theorem transform_add (x y : Word n d → ℂ) :
    Canonical.transform (x + y) = Canonical.transform x + Canonical.transform y := by
  funext l
  simp only [Pi.add_apply, ← Canonical.coefficients, mul_add, Finset.sum_add_distrib]

theorem transform_smul (c : ℂ) (x : Word n d → ℂ) :
    Canonical.transform (c • x) = c • Canonical.transform x := by
  funext l
  simp only [Pi.smul_apply, ← Canonical.coefficients, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

def forward (x : Register n d) : Register n d :=
  load (code n d).output (Canonical.transform (read (code n d).input x))

def backward (y : Register n d) : Register n d :=
  load (code n d).input (undo (read (code n d).output y))

theorem left_inverse {x : Register n d} (hx : x ∈ Source n d) :
    backward (n := n) (d := d) (forward (n := n) (d := d) x) = x := by
  rw [backward, forward, read_load, undo_transform, load_read _ hx]

theorem right_inverse {y : Register n d} (hy : y ∈ Target n d) :
    forward (n := n) (d := d) (backward (n := n) (d := d) y) = y := by
  rw [forward, backward, read_load, transform_undo, load_read _ hy]

theorem forward_inner {x y : Register n d} (hx : x ∈ Source n d) (hy : y ∈ Source n d) :
    ⟪forward (n := n) (d := d) x, forward (n := n) (d := d) y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [forward, forward, load_inner, Canonical.inner, ← load_inner (code n d).input,
    load_read _ hx, load_read _ hy]

theorem backward_inner {x y : Register n d} (hx : x ∈ Target n d) (hy : y ∈ Target n d) :
    ⟪backward (n := n) (d := d) x, backward (n := n) (d := d) y⟫_ℂ = ⟪x,y⟫_ℂ := by
  have h := forward_inner (n := n) (d := d) (x := backward (n := n) (d := d) x)
    (y := backward (n := n) (d := d) y) (load_mem _ _) (load_mem _ _)
  rw [right_inverse hx, right_inverse hy] at h
  exact h.symm

/-- The exact equivalence of the two physical subspaces. -/
def unitary (n d : ℕ) : Source n d ≃ₗᵢ[ℂ] Target n d where
  toFun x := ⟨forward (n := n) (d := d) x.val, load_mem _ _⟩
  invFun y := ⟨backward (n := n) (d := d) y.val, load_mem _ _⟩
  left_inv x := Subtype.ext (left_inverse x.property)
  right_inv y := Subtype.ext (right_inverse y.property)
  map_add' x y := by
    apply Subtype.ext
    exact (congrArg (load (code n d).output)
      (transform_add (read (code n d).input x.val) (read (code n d).input y.val))).trans
        (load_add _ _ _)
  map_smul' c x := by
    apply Subtype.ext
    exact (congrArg (load (code n d).output)
      (transform_smul c (read (code n d).input x.val))).trans (load_smul _ _ _)
  norm_map' x := by
    change ‖forward (n := n) (d := d) x.val‖ = ‖x.val‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      forward_inner x.property x.property]

abbrev FCode := ∀ m, GateBounds.Code (Images m) (Pairs m)
def data (F : FCode) : GateBounds.Data where
  R := YoungForm.young
  V := fun {_ _ _} => Canonical.vectors _
  S := code
  F := F

variable (F : FCode)

theorem valid_load (x : Word n d → ℂ) :
    (schur (data F) n d).valid (load (code n d).input x)
      (load (code n d).output (Canonical.transform x)) := by
  refine ⟨x, rfl, ?_⟩
  exact congrArg (load (code n d).output) (funext fun l => (Canonical.coefficients x l).symm)

theorem valid_iff {x y : Register n d} :
    (schur (data F) n d).valid x y ↔
      x ∈ Source n d ∧ forward (n := n) (d := d) x = y := by
  constructor
  · rintro ⟨ψ,rfl,rfl⟩
    refine ⟨load_mem _ _, ?_⟩
    change forward (n := n) (d := d) (load (code n d).input ψ) = _
    rw [forward, read_load]
    exact congrArg (load (code n d).output) (funext fun l => (Canonical.coefficients ψ l).symm)
  · rintro ⟨hx,rfl⟩
    let ψ := read (code n d).input x
    refine ⟨ψ, (load_read (code n d).input hx).symm, ?_⟩
    exact congrArg (load (code n d).output) (funext fun l => (Canonical.coefficients ψ l).symm)

theorem reverse_valid_iff {x y : Register n d} :
    (schur (data F) n d).valid x y ↔
      y ∈ Target n d ∧ backward (n := n) (d := d) y = x := by
  rw [valid_iff]
  constructor
  · rintro ⟨hx,rfl⟩
    exact ⟨load_mem _ _, left_inverse hx⟩
  · rintro ⟨hy,rfl⟩
    exact ⟨load_mem _ _, right_inverse hy⟩

theorem preimage {y : Register n d} (hy : y ∈ Target n d) :
    ∃! x, (schur (data F) n d).valid x y := by
  exact ⟨backward (n := n) (d := d) y, (reverse_valid_iff F).mpr ⟨hy,rfl⟩,
    fun _ hx => ((reverse_valid_iff F).mp hx).2.symm⟩

theorem valid_inner {x y u v : Register n d}
    (h : (schur (data F) n d).valid x y) (g : (schur (data F) n d).valid u v) :
    ⟪y,v⟫_ℂ = ⟪x,u⟫_ℂ := by
  obtain ⟨hx,rfl⟩ := (valid_iff F).mp h
  obtain ⟨hu,rfl⟩ := (valid_iff F).mp g
  exact forward_inner hx hu

end FourierSchur.Physical

end
end

-- Strip Law
section

/-! The conditional law of actual standard refinements. The proof sums
over standard tableaux themselves. An unextendible next entry is shown to
have zero probability by minimizing the position of that cell over all
refinements with the prescribed prefix. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset
open FourierSchur.Tableaux
namespace FourierSchur.StripLaw

variable {k d : ℕ} {s : Shape k}

def pool (G : SSYT s d) (T : SYT s) (i : Fin k) : Finset (Cell s) :=
  univ.filter fun c => i ≤ T.val c ∧ G.val c = letters G i

def branch (A : Finset (Cell s)) (c : Cell s) : ℝ :=
  (A.card : ℝ)⁻¹ * ∏ b ∈ A.erase c, (1 + ((content b : ℝ) - (content c : ℝ))⁻¹)

def step (G : SSYT s d) (T : SYT s) (i : Fin k) : ℝ :=
  branch (pool G T i) (T.val.symm i)

def agree (T U : SYT s) (n : ℕ) : Prop :=
  ∀ j : Fin k, j.val < n → U.val.symm j = T.val.symm j

def fibre (G : SSYT s d) (T : SYT s) (n : ℕ) : Finset (SYT s) :=
  univ.filter fun U => Refines G U ∧ agree T U n

def prefixProb (G : SSYT s d) (T : SYT s) (n : ℕ) : ℝ :=
  ∏ j : Fin k with j.val < n, step G T j

def law (G : SSYT s d) (T : SYT s) : ℝ :=
  if Refines G T then ∏ i, step G T i else 0

theorem mem_pool (G : SSYT s d) (T : SYT s) (i : Fin k) (c : Cell s) :
    c ∈ pool G T i ↔ i ≤ T.val c ∧ G.val c = letters G i := by simp [pool]

theorem next_mem (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k) :
    T.val.symm i ∈ pool G T i := by
  rw [mem_pool, ← ht, Equiv.apply_symm_apply]
  exact ⟨le_rfl,rfl⟩

theorem mem_fibre (G : SSYT s d) (T U : SYT s) (n : ℕ) :
    U ∈ fibre G T n ↔ Refines G U ∧ agree T U n := by simp [fibre]

theorem fibre_self (G : SSYT s d) (T : SYT s) (ht : Refines G T) (n : ℕ) :
    T ∈ fibre G T n := (mem_fibre G T T n).mpr ⟨ht,fun _ _ => rfl⟩

theorem content_separates (G : SSYT s d) (T : SYT s) (ht : Refines G T)
    (i : Fin k) : Set.InjOn (fun c => (content c : ℝ)) (pool G T i : Set (Cell s)) := by
  intro a ha b hb he
  have h₁ := ((mem_pool G T i a).mp ha).2
  have h₂ := ((mem_pool G T i b).mp hb).2
  have hs : letters G (T.val a) = letters G (T.val b) := by rw [ht, ht, h₁, h₂]
  change (content a : ℝ) = (content b : ℝ) at he
  have h : content a = content b := by exact_mod_cast he
  rcases lt_trichotomy (T.val a) (T.val b) with hab | hab | hab
  · have hh := Strip.strip_separation G T ht _ _ hab hs
    simp [axial, h] at hh
  · exact T.val.injective hab
  · have hh := Strip.strip_separation G T ht _ _ hab hs.symm
    simp [axial, h] at hh

theorem branch_sum (A : Finset (Cell s)) (ha : A.Nonempty)
    (hi : Set.InjOn (fun c => (content c : ℝ)) (A : Set (Cell s))) :
    ∑ c ∈ A, branch A c = 1 := by
  let e : Fin A.card ≃ ↥A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let f := fun j => (e j).val
  have hin : Function.Injective f := Subtype.val_injective.comp e.injective
  have hom (j : Fin A.card) : f j ∈ A := (e j).property
  have onto (c : Cell s) (hc : c ∈ A) : ∃ j, f j = c := by
    obtain ⟨j, hj⟩ := e.surjective ⟨c,hc⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  let x := fun j => (content (f j) : ℝ)
  have hx : Function.Injective x := fun i j h => hin (hi (hom i) (hom j) h)
  have hn : (A.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ha).ne'
  calc
    _ = ∑ i, (A.card : ℝ)⁻¹ * Refinement.weight x i := by
      symm
      refine sum_bij (fun i _ => f i) (fun i _ => hom i)
        (fun _ _ _ _ h => hin h) ?_ ?_
      · intro c hc
        obtain ⟨j,hj⟩ := onto c hc
        exact ⟨j, mem_univ _, hj⟩
      intro i _
      unfold branch Refinement.weight
      congr 1
      refine prod_bij (fun j _ => f j)
        (fun j hj => mem_erase.mpr ⟨hin.ne (mem_erase.mp hj).1,hom j⟩)
        (fun _ _ _ _ h => hin h) ?_ ?_
      · intro c hc
        obtain ⟨hne,hc'⟩ := mem_erase.mp hc
        obtain ⟨j,hj⟩ := onto c hc'
        exact ⟨j, mem_erase.mpr ⟨fun e' => hne (hj.symm.trans (congrArg f e')), mem_univ _⟩,hj⟩
      · intro j _
        simp [x]
    _ = 1 := by rw [← Finset.mul_sum, Refinement.weight_sum x hx, inv_mul_cancel₀ hn]

theorem pool_eq (G : SSYT s d) (T U : SYT s) (i : Fin k) (h : agree T U i.val) :
    pool G T i = pool G U i := by
  ext c
  simp only [mem_pool]
  have h₁ : T.val c < i → U.val c = T.val c := by
    intro hc
    exact U.val.symm_apply_eq.mp ((h _ hc).trans (T.val.symm_apply_apply _)) |>.symm
  have h₂ : U.val c < i → T.val c = U.val c := by
    intro hc
    exact T.val.symm_apply_eq.mp ((h _ hc).symm.trans (U.val.symm_apply_apply _)) |>.symm
  constructor
  · rintro ⟨hle, he⟩
    exact ⟨le_of_not_gt (fun hu => hle.not_gt ((h₂ hu).symm ▸ hu)),he⟩
  · rintro ⟨hle, he⟩
    exact ⟨le_of_not_gt (fun ht => hle.not_gt ((h₁ ht).symm ▸ ht)),he⟩

theorem prefix_eq (G : SSYT s d) (T U : SYT s) (n : ℕ) (h : agree T U n) :
    prefixProb G U n = prefixProb G T n := by
  refine prod_congr rfl fun i hi => ?_
  have hi' := (mem_filter.mp hi).2
  rw [step, step, pool_eq G T U i (fun j hj => h j (hj.trans hi')), h i hi']

theorem prefix_step (G : SSYT s d) (T : SYT s) (i : Fin k) :
    prefixProb G T (i.val + 1) = step G T i * prefixProb G T i.val := by
  have he : (univ.filter fun j : Fin k => j.val < i.val + 1) =
      insert i (univ.filter fun j : Fin k => j.val < i.val) := by
    ext j
    simp only [mem_insert, mem_filter, mem_univ, true_and]
    omega
  rw [prefixProb, he, prod_insert (by simp), prefixProb]

def child (G : SSYT s d) (T : SYT s) (i : Fin k) (c : Cell s) : Finset (SYT s) :=
  (fibre G T i.val).filter fun U => U.val.symm i = c

theorem child_eq (G : SSYT s d) (T : SYT s) (i : Fin k) (c : Cell s)
    (V : SYT s) (hv : V ∈ child G T i c) :
    child G T i c = fibre G V (i.val + 1) := by
  obtain ⟨hv',hvc⟩ := mem_filter.mp hv
  have hag := ((mem_fibre G T V i.val).mp hv').2
  ext U
  simp only [child, mem_filter, mem_fibre]
  constructor
  · rintro ⟨⟨hu,hag'⟩,huc⟩
    refine ⟨hu,fun j hj => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
    · exact (hag' j hlt).trans (hag j hlt).symm
    · have hj' := Fin.ext heq
      subst j
      exact huc.trans hvc.symm
  · rintro ⟨hu,hag'⟩
    exact ⟨⟨hu, fun j hj => (hag' j (Nat.lt_succ_of_lt hj)).trans (hag j hj)⟩,
      (hag' i (Nat.lt_succ_self _)).trans hvc⟩

/-- At a dead branch, minimize the location of the desired cell. The
preceding entry must block a swap, producing the zero Vandermonde factor. -/
theorem blocked_witness (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k)
    (c : Cell s) (hc : c ∈ pool G T i) (hdead : child G T i c = ∅) :
    ∃ b ∈ (pool G T i).erase c, row b = row c ∧ col b < col c ∧
      (content c : ℝ) - content b = 1 := by
  obtain ⟨U,hu,hmin⟩ := (fibre G T i.val).exists_min_image (fun V => V.val c)
    ⟨T, fibre_self G T ht i.val⟩
  obtain ⟨hur,hua⟩ := (mem_fibre G T U i.val).mp hu
  rw [pool_eq G T U i hua] at hc ⊢
  obtain ⟨hic,hletter⟩ := (mem_pool G U i c).mp hc
  have hlt : i < U.val c := by
    refine lt_of_le_of_ne hic ?_
    intro he
    have hx : U ∈ child G T i c := mem_filter.mpr
      ⟨hu,by rw [he, Equiv.symm_apply_apply]⟩
    rw [hdead] at hx
    exact notMem_empty U hx
  let j : Fin k := ⟨(U.val c).val-1, by omega⟩
  have hj : j.val + 1 = (U.val c).val := by unfold j; simp; omega
  have hij : i ≤ j := by omega
  have hjc : j < U.val c := by omega
  have hm : Monotone (letters G) := Tuple.monotone_sort _
  have heq : letters G j = letters G (U.val c) :=
    le_antisymm (hm hjc.le) (by rw [hur c,hletter]; exact hm hij)
  have hb : ¬CanSwap U j (U.val c) := by
    intro hs
    let V : SYT s := ⟨_, hs⟩
    have he : V.val = U.val.trans (Equiv.swap j (U.val c)) := rfl
    have hv : V ∈ fibre G T i.val := by
      refine (mem_fibre G T V i.val).mpr ⟨exchange_refines _ _ he heq hur, ?_⟩
      intro l hl
      have h₁ : l ≠ j := by omega
      have h₂ : l ≠ U.val c := by omega
      rw [he, Equiv.symm_trans_apply, Equiv.symm_swap,
        Equiv.swap_apply_of_ne_of_ne h₁ h₂, hua l hl]
    have hbad := hmin V hv
    change U.val c ≤ V.val c at hbad
    rw [he, Equiv.trans_apply, Equiv.swap_apply_right] at hbad
    exact hjc.not_ge hbad
  have hax := strip_blocked hur hj heq hb
  rw [axial, Equiv.symm_apply_apply] at hax
  have hx : (content c : ℝ) - content (U.val.symm j) = 1 := by exact_mod_cast hax
  have hmem : U.val.symm j ∈ (pool G U i).erase c := by
    refine mem_erase.mpr ⟨?_,(mem_pool G U i _).mpr ?_⟩
    · exact fun hh => hjc.ne (U.val.symm_apply_eq.mp hh)
    · rw [← hur, Equiv.apply_symm_apply, heq, hur c, hletter]
      exact ⟨hij,rfl⟩
  rcases blocked_axial U hj hb with ⟨hr,_⟩ | ⟨_,hneg⟩
  · rw [Equiv.symm_apply_apply] at hr
    unfold content at hax
    rw [hr] at hax
    exact ⟨_, hmem, hr, by omega, hx⟩
  · rw [axial, Equiv.symm_apply_apply] at hneg
    omega

theorem dead_branch (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k)
    (c : Cell s) (hc : c ∈ pool G T i) (hdead : child G T i c = ∅) :
    branch (pool G T i) c = 0 := by
  obtain ⟨b,hmem,_,_,hx⟩ := blocked_witness G T ht i c hc hdead
  unfold branch
  rw [prod_eq_zero hmem, mul_zero]
  rw [← neg_sub, hx]
  norm_num

theorem child_sum (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k)
    (ih : ∀ V, Refines G V →
      ∑ U ∈ fibre G V (i.val + 1), law G U = prefixProb G V (i.val + 1))
    (c : Cell s) (hc : c ∈ pool G T i) :
    ∑ U ∈ child G T i c, law G U = branch (pool G T i) c * prefixProb G T i.val := by
  rcases (child G T i c).eq_empty_or_nonempty with he | ⟨V,hv⟩
  · rw [he, sum_empty, dead_branch G T ht i c hc he, zero_mul]
  obtain ⟨hv',hvc⟩ := mem_filter.mp hv
  obtain ⟨hvr,hva⟩ := (mem_fibre G T V i.val).mp hv'
  rw [child_eq G T i c V hv, ih V hvr, prefix_step, prefix_eq G T V _ hva,
    step, hvc, pool_eq G T V i hva]

theorem fibre_sum_step (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k)
    (ih : ∀ V, Refines G V →
      ∑ U ∈ fibre G V (i.val + 1), law G U = prefixProb G V (i.val + 1)) :
    ∑ U ∈ fibre G T i.val, law G U = prefixProb G T i.val := by
  have hmap : ∀ U ∈ fibre G T i.val, U.val.symm i ∈ pool G T i := by
    intro U hu
    obtain ⟨hur,hua⟩ := (mem_fibre G T U i.val).mp hu
    rw [pool_eq G T U i hua]
    exact next_mem G U hur i
  calc
    _ = ∑ c ∈ pool G T i, ∑ U ∈ child G T i c, law G U :=
      (Finset.sum_fiberwise_of_maps_to (g := fun U : SYT s => U.val.symm i) hmap (law G)).symm
    _ = ∑ c ∈ pool G T i, branch (pool G T i) c * prefixProb G T i.val :=
      sum_congr rfl (child_sum G T ht i ih)
    _ = _ := by
      rw [← sum_mul, branch_sum _ ⟨_,next_mem G T ht i⟩ (content_separates G T ht i), one_mul]

theorem fibre_top (G : SSYT s d) (T : SYT s) (ht : Refines G T) :
    fibre G T k = {T} := by
  ext U
  rw [mem_singleton]
  constructor
  · intro hu
    have ha := ((mem_fibre G T U k).mp hu).2
    have he : U.val.symm = T.val.symm := Equiv.ext fun i => ha i i.isLt
    have he' := congrArg (fun e : Fin k ≃ Cell s => e.symm) he
    exact Subtype.ext he'
  · rintro rfl
    exact fibre_self _ _ ht _

theorem prefix_mass (G : SSYT s d) (n : ℕ) (hn : n ≤ k) :
    ∀ T, Refines G T →
    ∑ U ∈ fibre G T n, law G U = prefixProb G T n := by
  induction hn using Nat.decreasingInduction with
  | of_succ l hl ih =>
    exact fun T ht => fibre_sum_step G T ht ⟨l,hl⟩ ih
  | self =>
    intro T ht
    rw [fibre_top G T ht, sum_singleton, law, if_pos ht, prefixProb,
      filter_true_of_mem (fun i _ => i.isLt)]

theorem law_sum (G : SSYT s d) : ∑ T, law G T = 1 := by
  let T := standardize G
  have hm := prefix_mass G 0 (Nat.zero_le _) T (standardize_refines G)
  have he : ∑ U ∈ fibre G T 0, law G U = ∑ U, law G U := by
    refine sum_subset (subset_univ _) fun U _ h => ?_
    have hn : ¬Refines G U := fun hu =>
      h ((mem_fibre G T U 0).mpr ⟨hu,fun j hj => by omega⟩)
    rw [law, if_neg hn]
  rw [← he, hm]
  simp [prefixProb]

def tails (G : SSYT s d) (i : Fin k) : Finset (Fin k) :=
  univ.filter fun j => i ≤ j ∧ letters G i = letters G j

def denominator (G : SSYT s d) : ℝ := ∏ i, ((tails G i).card : ℝ)

theorem denominator_pos (G : SSYT s d) : 0 < denominator G := by
  refine Finset.prod_pos fun i _ => ?_
  exact_mod_cast Finset.card_pos.mpr (show (tails G i).Nonempty from
    ⟨i, mem_filter.mpr ⟨mem_univ _, le_rfl, rfl⟩⟩)

theorem pool_card (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k) :
    (pool G T i).card = (tails G i).card := by
  refine Finset.card_equiv T.val fun c => ?_
  simp only [mem_pool, tails, mem_filter, mem_univ, true_and, ht c]
  exact and_congr_right fun _ => eq_comm

theorem step_positions (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k) :
    step G T i = ((tails G i).card : ℝ)⁻¹ *
      ∏ j : Fin k with i < j ∧ letters G i = letters G j, Strip.factor T (i,j) := by
  rw [step, branch, pool_card G T ht]
  congr 1
  refine Finset.prod_equiv T.val ?_ ?_
  · intro c
    simp only [mem_erase, mem_pool, mem_filter, mem_univ, true_and, ← ht c]
    constructor
    · rintro ⟨hne,hic,hl⟩
      exact ⟨lt_of_le_of_ne hic (fun h => hne (T.val.eq_symm_apply.mpr h.symm)), hl.symm⟩
    · rintro ⟨h,h'⟩
      exact ⟨fun e => h.ne' (T.val.eq_symm_apply.mp e),h.le,h'.symm⟩
  · intro c _
    simp [Strip.factor, axial]

theorem step_pos (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k) :
    0 < step G T i := by
  rw [step_positions G T ht i]
  have hm : 0 < (tails G i).card := Finset.card_pos.mpr
    ⟨i,mem_filter.mpr ⟨mem_univ _,le_rfl,rfl⟩⟩
  refine mul_pos (by positivity) (Finset.prod_pos fun j hj => ?_)
  obtain ⟨h,h'⟩ := (mem_filter.mp hj).2
  unfold Strip.factor
  rcases Strip.strip_separation G T ht i j h h' with hp | hn
  · have hp' : (0:ℝ) < axial T i j := by
      exact_mod_cast (show (0:ℤ) < axial T i j by omega)
    exact add_pos zero_lt_one (inv_pos.mpr hp')
  · have hn' : (axial T i j : ℝ) ≤ -2 := by exact_mod_cast hn
    have hneg : (axial T i j : ℝ) < 0 := by linarith
    change 0 < 1 + (axial T i j : ℝ)⁻¹
    have hhi : -1 < 1 / (axial T i j : ℝ) := (lt_div_iff_of_neg hneg).mpr (by linarith)
    rw [one_div] at hhi
    linarith

theorem law_product (G : SSYT s d) (T : SYT s) (ht : Refines G T) :
    law G T = Strip.mass G T / denominator G := by
  rw [law, if_pos ht]
  simp_rw [step_positions G T ht]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, div_eq_inv_mul,
    Strip.mass, Strip.pairs, Finset.prod_filter, Fintype.prod_prod_type]
  simp only [denominator, prod_filter]

def exactCoeff (G : SSYT s d) (T : SYT s) : ℝ :=
  Strip.raw G T / Real.sqrt (denominator G)

theorem exactCoeff_sq (G : SSYT s d) (T : SYT s) : exactCoeff G T ^ 2 = law G T := by
  by_cases ht : Refines G T
  · rw [exactCoeff, div_pow, Strip.raw, if_pos ht, Real.sq_sqrt (Strip.mass_positive G T ht).le,
      Real.sq_sqrt (denominator_pos G).le, law_product G T ht]
  · simp [exactCoeff, Strip.raw_support G T ht, law, ht]

def explicitPositive (R : YoungSystem k) (G : SSYT s d) : Positive R G where
  coeff := exactCoeff G
  positive T ht := div_pos (Strip.raw_positive G T ht) (Real.sqrt_pos.mpr (denominator_pos G))
  support T ht := by rw [exactCoeff, Strip.raw_support G T ht, zero_div]
  norm_sq := by simp_rw [exactCoeff_sq, law_sum]
  fixed := by
    intro g hg T
    simp only [exactCoeff, ← mul_div_assoc, ← Finset.sum_div]
    rw [Stabilizer.promote R (letters G) (Tuple.monotone_sort _) (Strip.raw G)
      (Strip.raw_fixed G) g hg T]

theorem coefficient_sq {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    (T : SYT s) : v.coeff T ^ 2 = law G T := by
  rw [PositiveRefinement.unique_coeff R G v (explicitPositive R G)]
  exact exactCoeff_sq G T

theorem coefficient_product {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    (T : SYT s) (ht : Refines G T) :
    v.coeff T = ∏ i, Real.sqrt (step G T i) := by
  have he := coefficient_sq v T
  rw [law, if_pos ht] at he
  rw [← Real.sqrt_prod univ (fun i _ => (step_pos G T ht i).le),
    ← he, Real.sqrt_sq (v.positive T ht).le]

/-- The true conditional amplitude is the square root of the ratio of
squared norms on two nested spans of standard tableaux. -/
def conditional {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    (T : SYT s) (i : Fin k) : ℝ :=
  Real.sqrt ((∑ U ∈ fibre G T (i.val+1), v.coeff U ^ 2) /
    ∑ U ∈ fibre G T i.val, v.coeff U ^ 2)

theorem conditional_step {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    (T : SYT s) (ht : Refines G T) (i : Fin k) :
    conditional v T i = Real.sqrt (step G T i) := by
  have hp : 0 < prefixProb G T i.val := Finset.prod_pos fun j _ => step_pos G T ht j
  unfold conditional
  simp_rw [coefficient_sq]
  rw [prefix_mass G (i.val+1) i.isLt T ht, prefix_mass G i.val i.isLt.le T ht, prefix_step,
    mul_div_cancel_right₀ _ hp.ne']

theorem chain_rule {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    (T : SYT s) (ht : Refines G T) :
    v.coeff T = ∏ i, conditional v T i := by
  simp_rw [conditional_step v T ht]
  exact coefficient_product v T ht

/-- (B.3) with rows padded to the ambient shape size. -/
theorem conditional_amplitude {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    (T : SYT s) (ht : Refines G T) (i : Fin k) :
    conditional v T i = Real.sqrt (StripRows.rowProb G T i) := by
  rw [conditional_step v T ht]
  exact StripRows.amplitude_formula G T ht i

/-- Product over all equal-letter strips recovers the positive tableau vector. -/
theorem positive_amplitudes {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    (T : SYT s) : v.coeff T =
    if Refines G T then ∏ i, Real.sqrt (StripRows.rowProb G T i) else 0 := by
  by_cases ht : Refines G T
  · rw [if_pos ht, chain_rule v T ht]
    exact prod_congr rfl fun i _ => conditional_amplitude v T ht i
  · rw [if_neg ht, v.support T ht]

open FourierSchur.StripRows

def rowFibre (G : SSYT s d) (T : SYT s) (i r : Fin k) : Finset (SYT s) :=
  (fibre G T i.val).filter fun U => row (U.val.symm i) = r

theorem row_realization (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i r : Fin k)
    (hr : before T i r < after G i r) :
    (rowFibre G T i r).Nonempty := by
  obtain ⟨c,_,hc,hcol⟩ := row_exists (gt_lower G _) r _ hr
  have hm : c ∈ pool G T i := by
    change c ∈ remCells G T i
    rw [rem_iff G T ht i, hc, hcol]
    exact ⟨le_rfl,hr⟩
  rcases (child G T i c).eq_empty_or_nonempty with hd | ⟨U,hu⟩
  · obtain ⟨b,hb,he,hlt,_⟩ := blocked_witness G T ht i c hm hd
    have hmem : b ∈ remCells G T i := (mem_erase.mp hb).2
    have he' := ((rem_iff G T ht i b).mp hmem).1
    rw [he, hc, ← hcol] at he'
    exact (hlt.not_ge he').elim
  · obtain ⟨hu',he⟩ := mem_filter.mp hu
    exact ⟨U,mem_filter.mpr ⟨hu',by rw [he,hc]⟩⟩

theorem before_eq (T U : SYT s) (i : Fin k) (h : agree T U i.val) :
    before T i = before U i := by
  have hp : path T i.val = path U i.val := by
    ext c
    simp only [path,mem_filter,mem_univ,true_and]
    constructor
    · intro hc
      have he := U.val.symm_apply_eq.mp ((h _ hc).trans (T.val.symm_apply_apply _))
      rw [← he]
      exact hc
    · intro hc
      have he := T.val.symm_apply_eq.mp ((h _ hc).symm.trans (U.val.symm_apply_apply _))
      rw [← he]
      exact hc
  rw [before,before,hp]

theorem rowFibre_eq (G : SSYT s d) (T : SYT s) (i r : Fin k)
    (V : SYT s) (hv : V ∈ rowFibre G T i r) :
    rowFibre G T i r = fibre G V (i.val+1) := by
  obtain ⟨hv',hvr⟩ := mem_filter.mp hv
  have hva := ((mem_fibre G T V i.val).mp hv').2
  have hx : V ∈ child G T i (V.val.symm i) := mem_filter.mpr ⟨hv',rfl⟩
  rw [← child_eq G T i _ V hx]
  ext U
  simp only [rowFibre,child,mem_filter]
  refine and_congr_right fun hu => ?_
  have hua := ((mem_fibre G T U i.val).mp hu).2
  constructor
  · intro hur
    refine Subtype.ext (Prod.ext (hur.trans hvr.symm) (Fin.ext ?_))
    change (col (U.val.symm i)).val = (col (V.val.symm i)).val
    rw [current_col,current_col, ← before_eq T U i hua, ← before_eq T V i hva, hur,hvr]
  · intro he
    rw [he,hvr]

theorem fibre_eq (G : SSYT s d) (T U : SYT s) (n : ℕ) (h : agree T U n) :
    fibre G T n = fibre G U n := by
  ext V
  simp only [mem_fibre,agree]
  exact and_congr_right fun _ => ⟨fun h' j hj => (h' j hj).trans (h j hj).symm,
    fun h' j hj => (h' j hj).trans (h j hj)⟩

def rowAmplitude {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    (T : SYT s) (i r : Fin k) : ℝ :=
  Real.sqrt ((∑ U ∈ rowFibre G T i r, v.coeff U ^ 2) /
    ∑ U ∈ fibre G T i.val, v.coeff U ^ 2)

def formula (G : SSYT s d) (T : SYT s) (i r : Fin k) : ℝ :=
  let α := before T i
  let ν := after G i
  let m := (gt G ((letters G i).val + 1)).card - i.val
  let S := activeRows G i
  Real.sqrt ((∏ j ∈ S, ((ν j : ℝ) - j.val - α r + r.val)) /
    ((m : ℝ) * ∏ j ∈ S.erase r, ((α j : ℝ) - j.val - α r + r.val)))

/-- Equation (B.3), for every available row, using the squared norms
on the prefix and its row-conditioned subspace. -/
theorem conditional_row {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    (T : SYT s) (ht : Refines G T) (i r : Fin k) (hr : before T i r < after G i r) :
    rowAmplitude v T i r = formula G T i r := by
  obtain ⟨V,hv⟩ := row_realization G T ht i r hr
  have hvr := (mem_filter.mp hv).2
  obtain ⟨href,hag⟩ := (mem_fibre G T V i.val).mp (mem_filter.mp hv).1
  rw [rowAmplitude, rowFibre_eq G T i r V hv, fibre_eq G T V i.val hag]
  change conditional v V i = formula G T i r
  rw [conditional_step v V href,formula, before_eq T V i hag, ← hvr]
  exact displayed_formula G V href i

theorem row_product {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    (T : SYT s) : v.coeff T =
    if Refines G T then ∏ i, formula G T i (row (T.val.symm i)) else 0 := by
  by_cases ht : Refines G T
  · rw [if_pos ht, coefficient_product v T ht]
    exact prod_congr rfl fun i _ => displayed_formula G T ht i
  · rw [if_neg ht, v.support T ht]

theorem prefix_positive {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    (T : SYT s) (ht : Refines G T) (i : Fin k) :
    0 < ∑ U ∈ fibre G T i.val, v.coeff U ^ 2 :=
  Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨T, fibre_self G T ht _, pow_pos (v.positive T ht) 2⟩

theorem row_positive {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    (T : SYT s) (ht : Refines G T) (i r : Fin k) (hr : before T i r < after G i r) :
    0 < rowAmplitude v T i r := by
  obtain ⟨V,hv⟩ := row_realization G T ht i r hr
  have href := ((mem_fibre G T V i.val).mp (mem_filter.mp hv).1).1
  refine Real.sqrt_pos.mpr (div_pos ?_ (prefix_positive v T ht i))
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨V,hv,pow_pos (v.positive V href) 2⟩

/-- Lemma B.5 in the phase convention of (2.6). The first component gives
the actual ratio of prefix norms for every available row, with a nonzero
conditioning event. The second multiplies over all equal-letter strips.
No representation, vector, normalization or branching data are inputs. -/
theorem lemma_B_5 (G : SSYT s d) :
    (∀ T, Refines G T → ∀ i : Fin k,
      (0 < ∑ U ∈ fibre G T i.val, ((Canonical.vectors s G).coeff U)^2) ∧
      ∀ r, before T i r < after G i r →
        0 < rowAmplitude (Canonical.vectors s G) T i r ∧
        rowAmplitude (Canonical.vectors s G) T i r = formula G T i r) ∧
    ∀ T, (Canonical.vectors s G).coeff T =
      if Refines G T then
        ∏ a : Fin d, ∏ i : Fin k with letters G i = a, formula G T i (row (T.val.symm i))
      else 0 := by
  refine ⟨fun T ht i => ⟨prefix_positive _ T ht i, fun r hr =>
    ⟨row_positive _ T ht i r hr, conditional_row _ T ht i r hr⟩⟩, ?_⟩
  intro T
  rw [row_product, Finset.prod_fiberwise]

end FourierSchur.StripLaw

end
end

-- Hecke Presentation
section

/-! Simple modules, canonical basis, and continuous dependence in reduced-word
coordinates of the algebra itself, as well as in arbitrary matrix actions. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckePresentation
open Matrix Tableaux HeckeForm HeckeUnits
open Orthogonality.TypeA
variable {k : ℕ}
abbrev Pos := Set.Ioi (0 : ℝ)

def reduced (k : ℕ) (t : Pos) : Module.Basis (Perm k) ℂ (Blocks k) :=
  HeckeReduction.reducedBasis (relations t.property k) (generated t.property k) (dimension k)

theorem reduced_apply (t : Pos) (g : Perm k) :
    reduced k t g = eval (family t.val k) (HeckeReduction.word g) :=
  HeckeReduction.reducedBasis_apply _ _ _ _

theorem reduced_any (t : Pos) {w : List ℕ} (h : HeckeReduction.Reduced k 0 w) :
    eval (family t.val k) w = reduced k t (eval (adjacent k) w) :=
  HeckeReduction.eval_reduced _ _ _ h

theorem eval_cont (w : List ℕ) (s : Shape k) (U T : SYT s) :
    Continuous (fun t : Pos => eval (family t.val k) w s U T) := by
  induction w generalizing U with
  | nil => exact continuous_const
  | cons u w ih =>
    simp only [eval_cons, Pi.mul_apply, Matrix.mul_apply]
    apply continuous_finsetSum
    intro V _
    exact (continuousOn_iff_continuous_domRestrict.mp (family_cont u U V)).mul (ih V)

theorem matrix_cont (b : Module.Basis (Perm k) ℂ (Blocks k)) :
    Continuous (fun t : Pos => b.toMatrix (reduced k t)) := by
  apply continuous_matrix
  intro g h
  simp only [Module.Basis.toMatrix_apply, reduced_apply]
  have e (t : Pos) : b.repr (eval (family t.val k) (HeckeReduction.word h)) g =
      ∑ v : FourierLabel k,
        eval (family t.val k) (HeckeReduction.word h) v.1 v.2.1 v.2.2 *
        b.repr (unitBlock v.2.1 v.2.2) g := by
    conv_lhs => rw [← expansion (eval (family t.val k) (HeckeReduction.word h))]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  simp_rw [e]
  exact continuous_finsetSum _ fun v _ => (eval_cont _ _ _ _).mul continuous_const

theorem matrix_inverse_cont (b : Module.Basis (Perm k) ℂ (Blocks k)) :
    Continuous (fun t : Pos => (reduced k t).toMatrix b) := by
  have e (t : Pos) : (b.toMatrix (reduced k t))⁻¹ = (reduced k t).toMatrix b :=
    Matrix.inv_eq_right_inv (Module.Basis.toMatrix_mul_toMatrix_flip b (reduced k t))
  simp_rw [← e]
  apply continuous_iff_continuousAt.mpr
  intro t
  apply (continuousAt_matrix_inv _ _).comp (matrix_cont b).continuousAt
  rw [Ring.inverse_eq_inv']
  let := Module.Basis.invertibleToMatrix b (reduced k t)
  exact continuousAt_inv₀ (Matrix.isUnit_det_of_invertible _).ne_zero

theorem coordinates_cont (A : Blocks k) (g : Perm k) :
    Continuous (fun t : Pos => (reduced k t).repr A g) := by
  let b := reduced k ⟨1, (zero_lt_one : (0:ℝ) < 1)⟩
  have h := (matrix_inverse_cont b).matrix_mulVec
    (continuous_const (y := fun i => b.repr A i))
  simp only [Module.Basis.toMatrix_mulVec_repr] at h
  exact (continuous_apply g).comp h

theorem matrix_units_cont {s : Shape k} (U T : SYT s) (g : Perm k) :
    Continuous (fun t : Pos => (reduced k t).repr (unitBlock U T) g) :=
  coordinates_cont _ g

open HeckeClassification (coordinate HasType)

def identityModel (k : ℕ) : Blocks k ≃+* Blocks k := RingEquiv.refl _

theorem simple (s : Shape k) :
    letI := coordinate SYT (identityModel k) s
    IsSimpleModule (Blocks k) (SYT s → ℂ) :=
  HeckeClassification.hecke_simple (identityModel k) s

theorem inequivalent (s r : Shape k) (hne : s ≠ r) :
    letI := coordinate SYT (identityModel k) r
    ¬ HasType SYT (identityModel k) (SYT r → ℂ) s :=
  HeckeClassification.hecke_inequivalent (identityModel k) s r hne

theorem classification (V : Type) [AddCommGroup V] [Module (Blocks k) V]
    [IsSimpleModule (Blocks k) V] : ∃! s, HasType SYT (identityModel k) V s :=
  HeckeClassification.hecke_classification V (identityModel k)

theorem coordinate_action {s : Shape k} {i j : Fin k} (h : i.val + 1 = j.val)
    (t : Pos) (T U : SYT s) :
    letI := coordinate SYT (identityModel k) s
    (family t.val k i.val • (Pi.single T 1 : SYT s → ℂ)) U =
      (if U = T then (Hecke.p t.val (axial T i j) : ℂ) else 0) +
      if U.val = T.val.trans (Equiv.swap i j) then (Hecke.offDiag t.val (axial T i j) : ℂ) else 0 := by
  let := coordinate SYT (identityModel k) s
  change (family t.val k i.val s *ᵥ (Pi.single T 1 : SYT s → ℂ)) U = _
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, family_entry _ _ _ h, gen, apply_ite Complex.ofReal]

theorem orthonormal {s : Shape k} (U T : SYT s) :
    (∑ X, star ((Pi.single U 1 : SYT s → ℂ) X) * (Pi.single T 1 : SYT s → ℂ) X) =
      if U = T then 1 else 0 := by
  simp [Pi.single_apply, eq_comm]

theorem coordinates_span {s : Shape k} (v : SYT s → ℂ) :
    (∑ T, v T • (Pi.single T 1 : SYT s → ℂ)) = v := by
  funext U
  simp [Finset.sum_apply, Pi.single_apply]

/-- Lemma D.1. The relations and the universal mapping property present
the algebra over ℂ. The last clause measures continuity in the reduced
word basis with one coordinate for each permutation. -/
theorem lemma_D_1 (k : ℕ) (t : Pos) :
    HeckeReduction.Relations k ((t.val-t.val⁻¹:ℝ):ℂ) (family t.val k) ∧
    (∀ (B : Type) [Ring B] [Algebra ℂ B] (u : ℕ → B),
      HeckeReduction.Relations k ((t.val-t.val⁻¹:ℝ):ℂ) u →
        ∃! f : Blocks k →ₐ[ℂ] B, ∀ i, f (family t.val k i) = u i) ∧
    (∀ w, HeckeReduction.Reduced k 0 w →
      eval (family t.val k) w = reduced k t (eval (adjacent k) w)) ∧
    (∀ s : Shape k, letI := coordinate SYT (identityModel k) s
      IsSimpleModule (Blocks k) (SYT s → ℂ)) ∧
    (∀ (V : Type) [AddCommGroup V] [Module (Blocks k) V] [IsSimpleModule (Blocks k) V],
      ∃! s, HasType SYT (identityModel k) V s) ∧
    (∀ (s : Shape k) (T U : SYT s) (i j : Fin k), i.val + 1 = j.val →
      letI := coordinate SYT (identityModel k) s
      (family t.val k i.val • (Pi.single T 1 : SYT s → ℂ)) U =
        (if U = T then (Hecke.p t.val (axial T i j) : ℂ) else 0) +
        if U.val = T.val.trans (Equiv.swap i j) then (Hecke.offDiag t.val (axial T i j) : ℂ) else 0) ∧
    (∀ (s : Shape k) (U T : SYT s),
      (∑ X, star ((Pi.single U 1 : SYT s → ℂ) X) * (Pi.single T 1 : SYT s → ℂ) X) =
        if U = T then 1 else 0) ∧
    (∀ (s : Shape k) (U T : SYT s) (g : Perm k),
      Continuous (fun z : Pos => (reduced k z).repr (unitBlock U T) g)) := by
  refine ⟨relations t.property k, ?_, fun _ h => reduced_any t h,
    fun s => simple s, ?_, fun _ T U _ _ h => coordinate_action h t T U,
    fun _ U T => orthonormal U T, fun _ U T g => matrix_units_cont U T g⟩
  · intro B _ _ u hu
    exact universal t.property hu
  · intro V _ _ _
    exact classification V

end FourierSchur.HeckePresentation

end
end

-- SK Decompose
section

/-!
# A.6. Balanced special-unitary decomposition near the identity

The construction uses exactly 2^n−1 two-coordinate corrections.
For zero wires the list is empty and the determinant forces identity.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKDecompose
open Model

variable {n : ℕ}

theorem decompose_exact_count (U : UnitaryOn n)
    (hU : LinearMap.det U.toLinearEquiv.toLinearMap = 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (h : ∀ x, ‖x‖ = 1 → ‖U x - x‖ ≤ δ^2) :
    ∃ l : List (UnitaryOn n × UnitaryOn n),
      l.length = 2^n-1 ∧ (∀ p ∈ l, Good δ p) ∧
      ∀ x, ‖x‖ = 1 → ‖U x - run l x‖ ≤ (↑(2^n-1 : ℕ) : ℝ) * (100*δ^3) := by
  apply spectral_step U hU h
  intro b i j hij z hz he
  exact SKEmbed.balanced b i j hij z hz δ hδ hδ' he

theorem decompose (U : UnitaryOn n)
    (hU : LinearMap.det U.toLinearEquiv.toLinearMap = 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (h : ∀ x, ‖x‖ = 1 → ‖U x - x‖ ≤ δ^2) :
    ∃ l : List (UnitaryOn n × UnitaryOn n), l.length ≤ 2^n ∧
      (∀ p ∈ l, LinearMap.det p.1.toLinearEquiv.toLinearMap = 1 ∧
        LinearMap.det p.2.toLinearEquiv.toLinearMap = 1 ∧
        (∀ x, ‖x‖ = 1 → ‖p.1 x - x‖ ≤ 4*δ) ∧
        (∀ x, ‖x‖ = 1 → ‖p.2 x - x‖ ≤ 4*δ)) ∧
      (∀ x, ‖x‖ = 1 → ‖U x - run l x‖ ≤ (2:ℝ)^n * 100 * δ^3) := by
  obtain ⟨l,hl,hg,he⟩ := decompose_exact_count U hU hδ hδ' h
  exact ⟨l,hl.le.trans (Nat.sub_le _ _),hg,fun x hx => (he x hx).trans (widen hδ)⟩

end FourierSchur.SKDecompose

end
end

-- Flag Fourier
section

/-! Exact arithmetic means in the clean block. A Fourier preparation
produces equal amplitudes on all binary inputs. Its adjoint takes the
mean of the phases, including all their signs. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.FlagFourier
open Model NandCompiler Control UniformDigitCoin
open BinaryQFT (transform transform_cost transform_entry inverse_entry sum_at)
open scoped Classical

variable {n k u : ℕ}

abbrev width (n k u : ℕ) := n+k+1+u

def state (x : Bits n) (j : Bits k) (f : Bits 1) (v : Bits u) :=
  join (join (join x j) f) v

def zeroState (x : Bits n) (k u : ℕ) := state x (zeros k) (zeros 1) (zeros u)

def loc (n k : ℕ) : Layout (n+k) k n := (Equiv.sumComm (Fin k) (Fin n)).trans (flat n k)

def lift (n u : ℕ) (c : Circuit k) : Circuit (width n k u) :=
  place (flat _ u) (place (flat _ 1) (place (loc n k) c))

theorem lift_length (n u : ℕ) (c : Circuit k) : (lift n u c).length = c.length := by
  simp only [lift,place_length]

theorem lift_at (c : Circuit k) (ψ : Space (width n k u))
    (x : Bits n) (j : Bits k) (f : Bits 1) (v : Bits u) :
    run (lift n u c) ψ (state x j f v) =
      ∑ q : Bits k, Generation.entry k (run c) j q * ψ (state x q f v) := by
  have he (q : Bits k) : join x q = pack (loc n k) x q :=
    (MultiPhase.pack_swap x q).symm
  change split (flat _ u) (run (lift n u c) ψ) v (join (join x j) f) = _
  rw [lift,place_run]
  change split (flat _ 1) (run (place _ _) _) f (join x j) = _
  rw [place_run,he,← split_pack,place_run,BinaryQFT.run_at]
  apply Finset.sum_congr rfl
  intro q _
  rw [split_pack (loc n k),← he q]
  rfl

theorem lift_entry (c : Circuit k) (x y : Bits n) (p j : Bits k) (f g : Bits 1)
    (v r : Bits u) :
    run (lift n u c) (ket (state x p f v)) (state y j g r) =
      if y = x ∧ g = f ∧ r = v then Generation.entry k (run c) j p else 0 := by
  rw [lift_at]
  have e (q : Bits k) : ket (state x p f v) (state y q g r) =
      if y = x ∧ q = p ∧ g = f ∧ r = v then (1:ℂ) else 0 := by
    simp [ket,state,join_eq,and_assoc]
  simp only [e]
  rw [Finset.sum_eq_single p]
  · simp [ite_and]
  · intro q _ hq
    simp [hq]
  · simp

theorem number_zero (k : ℕ) : BinaryQFT.number (zeros k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [BinaryQFT.number_cons]
    change 2 * BinaryQFT.number (zeros k) + false.toNat = _
    rw [ih]
    rfl

def coeff (k : ℕ) : ℂ := ((Real.sqrt 2 : ℂ)^k)⁻¹

theorem transform_zero (j : Bits k) :
    Generation.entry k (run (transform k)) j (zeros k) = coeff k := by
  rw [transform_entry,number_zero]
  simp [Errors.kernel,Errors.phase,coeff]

theorem inverse_zero (j : Bits k) :
    Generation.entry k (run (dagger (transform k))) (zeros k) j = coeff k := by
  rw [inverse_entry,number_zero]
  simp [coeff]

theorem coeff_sq (k : ℕ) : coeff k * coeff k = ((2:ℂ)^k)⁻¹ := by
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [coeff,← mul_inv,← mul_pow,← sq,hs]

theorem spread (x : Bits n) (k u : ℕ) :
    run (lift n u (transform k)) (ket (zeroState x k u)) =
      ∑ q : Bits k, coeff k • ket (state x q (zeros 1) (zeros u)) := by
  apply PiLp.ext
  intro s
  obtain ⟨s,v,rfl⟩ := join_surj (n := n+k+1) (a := u) s
  obtain ⟨s,f,rfl⟩ := join_surj (n := n+k) (a := 1) s
  obtain ⟨y,j,rfl⟩ := join_surj (n := n) (a := k) s
  change run _ (ket (state x (zeros k) (zeros 1) (zeros u))) (state y j f v) = _
  rw [lift_entry,transform_zero,sum_at,Finset.sum_eq_single j]
  · simp [state,ket,join_eq,and_assoc]
  · intro i _ hi
    simp [state,ket,join_eq,hi.symm]
  · simp

def sandwich (c : Circuit (width n k u)) : Circuit (width n k u) :=
  lift n u (transform k) ++ c ++ lift n u (dagger (transform k))

theorem cost (c : Circuit (width n k u)) :
    (sandwich (n := n) (k := k) (u := u) c).length ≤ 2*(k^2+k)+c.length := by
  rw [sandwich,List.length_append,List.length_append,lift_length,lift_length,dagger_cost]
  have h := transform_cost k
  omega

theorem mean (x : Bits n) (a : Bits k → ℂ) (c : Circuit (width n k u))
    (h : ∀ j, run c (ket (state x j (zeros 1) (zeros u))) =
      a j • ket (state x j (zeros 1) (zeros u))) (y : Bits n) (j : Bits k)
    (f : Bits 1) (v : Bits u) :
    let d := sandwich (n := n) (k := k) (u := u) c
    let out := run d (ket (zeroState x k u)) (state y j f v)
    (y ≠ x → out = 0) ∧
      (y = x → j = zeros k → f = zeros 1 → v = zeros u → out = (∑ q, a q) / (2:ℂ)^k) := by
  dsimp only [sandwich]
  rw [run_append,run_append,spread,map_sum,map_sum,sum_at]
  simp only [map_smul,h,PiLp.smul_apply,smul_eq_mul,lift_entry]
  constructor
  · intro hy
    simp [hy]
  · rintro rfl rfl rfl rfl
    simp only [inverse_zero,ite_true,and_self,div_eq_mul_inv,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun q _ => by rw [← coeff_sq]; ring)

theorem join_at {a b : ℕ} (x : Bits a) (y : Bits b) (i : Fin (a+b)) :
    join x y i = if h : i.val < a then x ⟨i.val,h⟩ else y ⟨i.val-a,by omega⟩ := by
  obtain ⟨j,rfl⟩ := (flat a b).surjective i
  cases j with
  | inl j =>
    change join x y (left a b j) = if h : j.val < a then x ⟨j.val,h⟩ else y ⟨j.val-a,by omega⟩
    rw [join_left,dif_pos j.isLt]
  | inr j =>
    change join x y (right a b j) = if h : a+j.val < a then x ⟨a+j.val,h⟩ else y ⟨a+j.val-a,by omega⟩
    rw [join_right,dif_neg (by omega)]
    simp

def castCircuit {a b : ℕ} (h : a = b) (c : Circuit a) : Circuit b := h ▸ c

theorem cast_length {a b : ℕ} (h : a = b) (c : Circuit a) :
    (castCircuit h c).length = c.length := by subst b; rfl

def agrees {a b : ℕ} (x : Bits a) (y : Bits b) : Prop :=
  ∀ (i : Fin a) (j : Fin b), i.val = j.val → x i = y j

theorem transport {a b : ℕ} (h : a = b) (c : Circuit a) {x y : Bits a} {s t : Bits b}
    (hx : agrees x s) (hy : agrees y t) :
    run (castCircuit h c) (ket s) t = run c (ket x) y := by
  subst b
  rw [funext (fun i => hx i i rfl),funext (fun i => hy i i rfl)]
  rfl

theorem regroup (x : Bits n) (j : Bits k) (f : Bits 1) (v : Bits u) :
    agrees (state x j f v) (join x (join (join j f) v)) := by
  intro i l e
  unfold state
  simp only [join_at]
  split_ifs <;> first | rfl | omega | congr 1; apply Fin.ext; simp only; omega

theorem join_zero (a b : ℕ) : join (zeros a) (zeros b) = zeros (a+b) := by
  funext i
  rw [join_at]
  split <;> rfl

theorem regroup_zero (x : Bits n) (k u : ℕ) :
    agrees (zeroState x k u) (join x (zeros (k+1+u))) := by
  simpa only [join_zero,zeroState] using regroup x (zeros k) (zeros 1) (zeros u)

theorem project (x : Bits n) (a : Bits k → ℂ) (c : Circuit (width n k u))
    (h : ∀ j, run c (ket (state x j (zeros 1) (zeros u))) =
      a j • ket (state x j (zeros 1) (zeros u))) (y : Bits n) (t : Bits (k+1+u)) :
    let d := castCircuit (by unfold width; omega : width n k u = n+(k+1+u))
      (sandwich (n := n) (k := k) (u := u) c)
    let out := run d (ket (join x (zeros (k+1+u)))) (join y t)
    (y ≠ x → out = 0) ∧ (y = x → t = zeros (k+1+u) → out = (∑ q, a q) / (2:ℂ)^k) := by
  intro d o
  constructor
  · intro hy
    obtain ⟨s,v,rfl⟩ := join_surj (n := k+1) (a := u) t
    obtain ⟨j,f,rfl⟩ := join_surj (n := k) (a := 1) s
    unfold o d
    rw [transport _ _ (regroup_zero x k u) (regroup y j f v)]
    exact (mean x a c h y j f v).1 hy
  · intro hy ht
    unfold o d
    rw [ht,transport _ _ (regroup_zero x k u) (regroup_zero y k u)]
    exact (mean x a c h y (zeros k) (zeros 1) (zeros u)).2 hy rfl rfl rfl

end FourierSchur.FlagFourier

end
end

-- MPS Coordinates
section

/-! # Appendix E.1. Grids, binary coordinates and physical sign conventions -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.MPSCoordinates
open FourierSchur.Model FourierSchur.Control FourierSchur.MPSCore
open FourierSchur.ExactThree (ket ket_inner zeroBits)
open FourierSchur.BinaryQFT (number number_lt label)
open FourierSchur.Toffoli (flipAt)

variable {p q : ℕ}

def index (p : ℕ) : Bits p ≃ Fin (2^p) :=
  Equiv.ofBijective (fun x => ⟨number x,number_lt x⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun _ _ h => BinaryQFT.number_injective p (congrArg Fin.val h), by simp [Bits]⟩)

theorem number_sum (x : Bits p) : number x = ∑ i : Fin p, 2^i.val * (x i).toNat := by
  induction p with
  | zero => simp [number]
  | succ p ih =>
    rw [BinaryQFT.number_cons,ih,Fin.sum_univ_succ,Finset.mul_sum]
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ']
    rw [add_comm]
    simp only [mul_assoc]

theorem number_pair (x : Bits p) (y : Bits q) :
    number (pack (flat p q) y x) = number x + 2^p * number y := by
  have hl : ∀ i : Fin p, pack (flat p q) y x (i.castAdd q) = x i :=
    fun i => pack_left (flat p q) y x i
  have hr : ∀ i : Fin q, pack (flat p q) y x (i.natAdd p) = y i :=
    fun i => pack_right (flat p q) y x i
  rw [number_sum,Fin.sum_univ_add,number_sum,number_sum,Finset.mul_sum]
  simp only [hl,hr,Fin.val_castAdd,Fin.val_natAdd,pow_add,mul_assoc]

def flatten (p : ℕ) (f : ℕ → ℕ → ℂ) (j : ℕ) : ℂ :=
  f (j % (2^p)) (j / (2^p))

def line (p : ℕ) (f : ℕ → ℂ) : Space p := cell f p 0

def plane (p : ℕ) (f : ℕ → ℕ → ℂ) : Space (p+p) := cell (flatten p f) (p+p) 0

theorem line_at (x : Bits p) (f : ℕ → ℂ) : line p f x = f (number x) := by
  simp [line, cell_apply]

theorem plane_at (x y : Bits p) (f : ℕ → ℕ → ℂ) :
    plane p f (pack (flat p p) y x) = f (number x) (number y) := by
  rw [plane,cell_apply,mul_zero,add_zero,flatten,number_pair,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (number_lt x),Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (number_lt x),zero_add]

def pairIndex (p : ℕ) : Bits (p+p) ≃ Fin (2^p) × Fin (2^p) :=
  (splitBits (flat p p)).trans ((Equiv.sigmaEquivProd _ _).trans
    ((Equiv.prodComm _ _).trans (Equiv.prodCongr (index p) (index p))))

theorem pairIndex_at (x y : Bits p) :
    pairIndex p (pack (flat p p) y x) = (index p x, index p y) := by
  simp [pairIndex, pack]

theorem line_norm_sq (p : ℕ) (f : ℕ → ℂ) :
    ‖line p f‖^2 = ∑ i : Fin (2^p), ‖f i‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Fintype.sum_equiv (index p) _ _ fun x => by rw [line_at]; rfl

theorem plane_norm_sq (p : ℕ) (f : ℕ → ℕ → ℂ) :
    ‖plane p f‖^2 = ∑ ij : Fin (2^p) × Fin (2^p), ‖f ij.1 ij.2‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Fintype.sum_equiv (pairIndex p)
  intro v
  obtain ⟨⟨y,x⟩,he⟩ := (splitBits (flat p p)).symm.surjective v
  change pack (flat p p) y x = v at he
  subst v
  rw [plane_at,pairIndex_at]
  rfl

theorem line_dist_sq (p : ℕ) (f g : ℕ → ℂ) :
    ‖line p f - line p g‖^2 = ∑ i : Fin (2^p), ‖f i - g i‖^2 := by
  exact line_norm_sq p (fun i => f i - g i)

theorem plane_dist_sq (p : ℕ) (f g : ℕ → ℕ → ℂ) :
    ‖plane p f - plane p g‖^2 =
      ∑ ij : Fin (2^p) × Fin (2^p), ‖f ij.1 ij.2 - g ij.1 ij.2‖^2 := by
  exact plane_norm_sq p (fun i j => f i j - g i j)

/-- Changing the origin by half a period is exactly one NOT gate. -/
theorem negate_bit (i : Fin p) :
    ∃ c : Circuit p, c.length ≤ 1 ∧ ∀ (ψ : Space p) (x : Bits p),
      run c ψ x = ψ (flipAt i x) := by
  obtain ⟨c,hc,he⟩ := Toffoli.x_gate i
  refine ⟨c,hc,?_⟩
  intro ψ x
  have h := (run c).inner_map_map (ket (flipAt i x)) ψ
  have hw : run c (ket (flipAt i x)) = ket x := by
    change run c (Toffoli.basis (flipAt i x)) = _
    rw [he]
    change ket (flipAt i (flipAt i x)) = _
    rw [Toffoli.flip_twice]
  rw [hw,ket_inner,ket_inner] at h
  exact h

theorem signed_index (x : Bits (p+1)) :
    (number (flipAt (Fin.last p) x) : ℤ) - ((2^(p+1) / 2 : ℕ) : ℤ) =
      Grid.signed (label (p+1) x) := by
  have hi : (fun i : Fin p => flipAt (Fin.last p) x i.castSucc) =
      (fun i : Fin p => x i.castSucc) := by
    funext i
    exact Toffoli.flip_other (Fin.castSucc_lt_last i).ne x
  rw [BinaryQFT.signed_label,BinaryQFT.number_snoc,hi,Toffoli.flip_same,
    BinaryQFT.number_snoc x,show (2:ℕ)^(p+1)/2 = 2^p by rw [pow_succ]; omega]
  cases x (Fin.last p) <;> simp [pow_succ]
  ring

/-- This converts the unsigned ascending order of a truncated sample array
to the signed-residue convention of the Fourier transform. -/
theorem signed_line (p : ℕ) (f : ℤ → ℂ) :
    ∃ c : Circuit (p+1), c.length ≤ 1 ∧
      run c (line (p+1) (fun i => f ((i:ℤ) - ((2^(p+1)/2:ℕ):ℤ)))) =
        BinaryQFT.encode (p+1) (fun j => f (Grid.signed j)) := by
  obtain ⟨c,hc,he⟩ := negate_bit (Fin.last p)
  refine ⟨c,hc,?_⟩
  apply PiLp.ext
  intro x
  rw [he,line_at,signed_index,BinaryQFT.encode_at]

/-- Only two NOT gates are needed on a square grid. -/
theorem signed_plane (p : ℕ) (f : ℤ → ℤ → ℂ) :
    ∃ c : Circuit (p+1+(p+1)), c.length ≤ 2 ∧ ∀ x y : Bits (p+1),
      run c (plane (p+1) (fun i j => f ((i:ℤ) - ((2^(p+1)/2:ℕ):ℤ))
        ((j:ℤ) - ((2^(p+1)/2:ℕ):ℤ)))) (pack (flat (p+1) (p+1)) y x) =
        f (Grid.signed (label (p+1) x)) (Grid.signed (label (p+1) y)) := by
  let e := flat (p+1) (p+1)
  let i := Fin.last p
  obtain ⟨c,hc,h⟩ := negate_bit i
  let e' : Layout (p+1+(p+1)) (p+1) (p+1) := (Equiv.sumComm _ _).trans e
  have hp : ∀ x y : Bits (p+1), pack e y x = pack e' x y := by
    intro x y
    funext j
    obtain ⟨j,rfl⟩ := e.surjective j
    cases j with
    | inl j => exact (pack_left e y x j).trans (pack_right e' x y j).symm
    | inr j => exact (pack_right e y x j).trans (pack_left e' x y j).symm
  refine ⟨place e' c ++ place e c,?_,?_⟩
  · rw [List.length_append,place_length,place_length]
    omega
  intro x y
  rw [run_append,← split_pack e,place_run,h,split_pack e,hp (flipAt i x) y]
  rw [← split_pack e',place_run,h,split_pack e',← hp (flipAt i x) (flipAt i y)]
  unfold e i
  rw [plane_at,signed_index,signed_index]

end FourierSchur.MPSCoordinates

end
end

-- Duhamel Endpoint
section

/-! # G.4. Formal pulse accuracy to vector error
Constants and the threshold on L are explicit. The radius at which
the logarithmic estimate is taken may be decreased from the radius at
which formal accuracy is supplied.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelEndpoint

open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelJet
open FourierSchur.FreeWords FourierSchur.DuhamelDynkin FourierSchur.DuhamelEvaluation
open FourierSchur.DuhamelRemainder FourierSchur.DuhamelTransfer
open FourierSchur.DuhamelPower FourierSchur.DuhamelQuartic Finset PowerSeries

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {X : ι → End E} {F : Flow X} {L N : ℕ} {s τ W M K ρ r Z A : ℝ}

theorem weight_mono (L : ℕ) (f : Series ι) (hr : 0 ≤ r) (hle : r ≤ ρ) :
    weight L r f ≤ weight L ρ f :=
  sum_le_sum fun n _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hr hle n) (mass_nonneg _)

theorem discrepancy_bound (hρ : 0 < ρ) (w : Word ι) (U DU : Series ι)
    (hc : constantCoeff U = 1) (hu : weight L ρ (1-U) ≤ 1/2)
    (hd : ∀ n, coeff n (DU * U) = n • coeff n U)
    (he : weight L ρ (series w - U) ≤ 1/4) :
    discrepancy L ρ w (fun n => coeff (n+1) DU) ≤
      20 * L * weight L ρ (series w - U) := by
  have h := logarithmic_constant hρ U (series w) DU (radial w)
    hc (constant_series _) hu he (fun n _ => hd n) (fun n _ => radial_deriv _ n)
  have hm (a b : Poly ι) : mass (a-b) = mass (b-a) := by
    rw [← mass_neg, neg_sub]
  unfold discrepancy
  simp only [coeff_radial] at h
  simpa only [hm] using h

theorem formal_transfer (hL : 1 ≤ L) (hW : 0 ≤ W) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hρ : 0 < ρ) (hm : M ≤ K*ρ) (hs : |s| * K ≤ r) (hr : r*L ≤ 1)
    (hz : 2*W*(20+1) ≤ Real.exp (Z*L)) (hA : r ≤ Real.exp (-A-Z))
    (w : Word ι) (hw : w.length ≤ N) (hc : charge id w * M ≤ K)
    (ht : |s| * charge id w ≤ τ)
    (U DU : Series ι) (hu₀ : constantCoeff U = 1)
    (hu : weight L ρ (1-U) ≤ 1/2)
    (hd : ∀ n, coeff n (DU * U) = n • coeff n U)
    (he : weight L ρ (series w - U) ≤ 1/4)
    (hmass : weight L ρ (series w - U) ≤ r^L)
    (y z : ℝ → E) (B : ℕ → End E)
    (hp : ∀ n < L, Realizes X (n+1) (coeff (n+1) DU) (B n))
    (hy : ∀ u, |u| ≤ |s| → HasDerivAt y ((∑ n ∈ range L, u^n • B n (y u)) + z u) u)
    (hb : ∀ u, |u| ≤ |s| → ‖z u‖ ≤ W*K*(|s| * K)^L)
    (h : ∀ u, |u| ≤ |s| → Moment F L N τ W M u (y u)) :
    ‖evolve F w s (y 0) - y s‖ ≤ Real.exp (-A*L) := by
  have h₀ : 0 ≤ r := (mul_nonneg (abs_nonneg _) hK).trans hs
  have h₁ : r ≤ 1 := (le_mul_of_one_le_right h₀ (by exact_mod_cast hL : (1:ℝ) ≤ L)).trans hr
  let p := fun n => coeff (n+1) DU
  have hc' : discrepancy L ρ w p ≤ 20*L*r^L :=
    (discrepancy_bound hρ w U DU hu₀ hu hd he).trans
      (mul_le_mul_of_nonneg_left hmass (by positivity))
  refine (vector_transfer hW hM hK hρ.le hm (hs.trans h₁) w hw hc ht y z B p hp hy hb h).trans ?_
  have hw' : 0 ≤ discrepancy L ρ w p := sum_nonneg fun n _ =>
    mul_nonneg (pow_nonneg hρ.le _) (mass_nonneg _)
  refine le_trans ?_ (exponential_error hL hK (by positivity : 0 ≤ 2*W) (by norm_num : (0:ℝ) ≤ 20)
    hs hr hc' (le_refl _) hz hA)
  gcongr
  linarith

theorem radial_realizes (P : LieForm ι 4) (X : ι → End E) (n : ℕ) :
    Realizes X (n+1) (coeff (n+1) (radialY (P.value letter))) (term (P.value X) n) := by
  rw [radial_term, term, term]
  split
  · subst n; exact (realize_form X P).smul _
  · exact Realizes.zero _ _

/-- The constant degree-four branch. The ideal path is parameterized
by physical time, and the amplitude enters as its fourth power. -/
theorem quartic_transfer (hL : 4 ≤ L) (hW : 0 ≤ W) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hρ : 0 < ρ) (hm : M ≤ K*ρ) (hs : |s| * K ≤ r) (hr : r*L ≤ 1)
    (hz : 2*W*(20+1) ≤ Real.exp (Z*L)) (hA : r ≤ Real.exp (-A-Z))
    (w : Word ι) (hw : w.length ≤ N) (hc : charge id w * M ≤ K)
    (ht : |s| * charge id w ≤ τ)
    (P : LieForm ι 4) (hb : 4 * ρ^4 * mass (P.value letter) ≤ 1/3)
    (he : weight L ρ (series w - ideal (P.value letter)) ≤ 1/4)
    (hmass : weight L ρ (series w - ideal (P.value letter)) ≤ r^L)
    (y : ℝ → E)
    (hy : ∀ t, HasDerivAt y (P.value X (y t)) t)
    (h : ∀ u, |u| ≤ |s| → Moment F L N τ W M u (y (u^4))) :
    ‖evolve F w s (y 0) - y (s^4)‖ ≤ Real.exp (-A*L) := by
  let f := fun u : ℝ => y (u^4)
  have ht' (u : ℝ) (_ : |u| ≤ |s|) :
      HasDerivAt f ((∑ n ∈ range L, u^n • term (P.value X) n (f u)) + 0) u := by
    rw [derivative_sum hL, add_zero]
    simpa [f, Function.comp_def] using! (hy (u^4)).scomp u ((hasDerivAt_id' u).pow 4)
  have h0 : f 0 = y 0 := by simp [f]
  rw [← h0]
  exact formal_transfer (by omega) hW hM hK hρ hm hs hr hz hA w hw hc ht
    (ideal (P.value letter)) (radialY (P.value letter)) (ideal_constant _)
    (weight_ideal hL hρ.le _ hb) (ideal_degree _) he hmass f (fun _ => 0)
    (term (P.value X)) (fun n _ => radial_realizes P X n) ht'
    (fun _ _ => by rw [norm_zero]; positivity) h

end FourierSchur.DuhamelEndpoint

end
end

-- Duhamel Tangent
section

/-! # Matching tangent vectors for actual and formal evolution -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelTangent

open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelJet FourierSchur.DuhamelPower
open FourierSchur.DuhamelSeries FourierSchur.DuhamelRemainder FourierSchur.FreeWords Finset PowerSeries
open Filter Topology

variable {ι E R : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedRing R] [NormedAlgebra ℂ R]

def scaled (a : ℝ) (w : Word ι) : Word ι := w.map fun p => (p.1,p.2*a)

theorem cost_scaled (a : ℝ) (w : Word ι) : charge id (scaled a w) = charge id w * |a| := by
  induction w with
  | nil => simp [charge, scaled]
  | cons b w ih =>
    change |b.2*a| + charge id (scaled a w) = (|b.2| + charge id w)*|a|
    rw [ih, abs_mul, add_mul]

theorem series_append (w v : Word ι) : series (w++v) = series v * series w := by
  induction w with
  | nil => simp [series]
  | cons a w ih =>
    cases a
    rw [List.cons_append, series, ih, series, mul_assoc]

def linear {S : Type*} [Ring S] [Algebra ℂ S] (Y : ι → S) : Word ι → S
  | [] => 0
  | (i,b)::w => linear Y w + (b:ℂ) • Y i

variable {Y : ι → End E} (F : Flow Y)

theorem evolve_append (w v : Word ι) (s : ℝ) :
    evolve F (w++v) s = evolve F v s * evolve F w s := by
  induction w with
  | nil => simp [evolve]
  | cons a w ih =>
    cases a
    rw [List.cons_append, evolve, ih, evolve, mul_assoc]

theorem evolve_scaled (a s : ℝ) (w : Word ι) :
    evolve F (scaled a w) s = evolve F w (s*a) := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    obtain ⟨i,b⟩ := z
    change evolve F ((i,b*a)::scaled a w) s = _
    rw [evolve, evolve, ih, mul_assoc, mul_comm a]

theorem physical_deriv (w : Word ι) (v : E) :
    HasDerivAt (fun a => evolve F w a v) (linear Y w v) 0 := by
  induction w generalizing v with
  | nil => exact hasDerivAt_const _ _
  | cons z w ih =>
    obtain ⟨i,b⟩ := z
    have h := moving_deriv (evolve F w) (linear Y w) 0 (evolve_norm F w) ih
      (scaled_orbit F i b 0 v)
    simpa only [evolve, Module.End.mul_apply, mul_zero, F.zero, Module.End.one_apply,
      evolve_zero, linear, LinearMap.add_apply, LinearMap.smul_apply, Complex.coe_smul] using h

variable {L : ℕ} {ρ : ℝ} (T : Series ι →ₐ[ℂ] R)

theorem projected (u v : Series ι) (hT : ∀ f, ‖T f‖ = weight L ρ f)
    (h : ∀ n ≤ L, coeff n u = coeff n v) : T u = T v := by
  apply sub_eq_zero.mp
  rw [← map_sub, ← norm_eq_zero, hT, weight]
  refine sum_eq_zero fun n hn => ?_
  rw [map_sub, h n (by simpa using hn), sub_self, mass_zero, mul_zero]

theorem project_pulse (hT : ∀ f, ‖T f‖ = weight L ρ f) (i : ι) (b : ℝ) :
    T (pulseSeries i b) = ∑ n ∈ range (L+1),
      factor b n • T (C (letter i ^ n) * X^n) := by
  have h : T (pulseSeries i b) = T (∑ n ∈ range (L+1),
      (factor b n : ℂ) • (C (letter i ^ n) * X^n)) := by
    apply projected T _ _ hT
    intro m hm
    rw [pulseSeries, coeff_mk, map_sum, sum_eq_single m]
    · rw [coeff_smul, coeff_C_mul_X_pow, if_pos rfl]
    · intro n _ hn
      rw [coeff_smul, coeff_C_mul_X_pow, if_neg (Ne.symm hn), smul_zero]
    · intro h
      exact (h (mem_range.mpr (Nat.lt_succ_of_le hm))).elim
  simp only [map_sum, map_smul] at h
  simpa only [Complex.coe_smul] using h

theorem factor_slope (b : ℝ) (n : ℕ) :
    HasDerivAt (fun a => factor (b*a) n) (if n = 1 then b else 0) 0 := by
  cases n with
  | zero => simpa [factor] using hasDerivAt_const (0:ℝ) (1:ℝ)
  | succ n =>
    have hh := (factor_deriv (b*0) n).comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_mul b)
    cases n <;> simpa [factor, Function.comp_def] using hh

theorem pulse_tangent (hL : 1 ≤ L) (hT : ∀ f, ‖T f‖ = weight L ρ f)
    (i : ι) (b : ℝ) :
    HasDerivAt (fun a => T (pulseSeries i (b*a))) (b • T (C (letter i) * X)) 0 := by
  simp_rw [project_pulse T hT]
  have h : b • T (C (letter i) * X) =
      ∑ n ∈ range (L+1), (if n = 1 then b else 0) • T (C (letter i ^ n) * X^n) := by
    rw [sum_eq_single 1]
    · simp
    · intro n _ hn; simp [hn]
    · exact fun h => (h (mem_range.mpr (by omega))).elim
  rw [h]
  refine HasDerivAt.fun_sum fun n _ => ?_
  exact (factor_slope b n).smul_const _

theorem pulse_zero (i : ι) : pulseSeries i 0 = 1 := by
  ext n : 1
  cases n <;> simp [pulseSeries, factor]

theorem scale_zero (w : Word ι) : series (scaled 0 w) = 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    change series ((i,b*0)::scaled 0 w) = _
    rw [series, mul_zero, pulse_zero, ih, mul_one]

def generator (i : ι) : Series ι := C (letter i) * X

theorem formal_deriv (hL : 1 ≤ L) (hT : ∀ f, ‖T f‖ = weight L ρ f)
    (w : Word ι) :
    HasDerivAt (fun a => T (series (scaled a w))) (T (linear generator w)) 0 := by
  induction w with
  | nil => simpa [scaled, series, linear] using hasDerivAt_const (0:ℝ) (1:R)
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    have h := ih.mul (pulse_tangent T hL hT i b)
    change HasDerivAt (fun a => T (series ((i,b*a)::scaled a w))) _ _
    simp only [linear, map_add, map_smul]
    simp only [Complex.coe_smul]
    simpa only [series, map_mul, mul_zero, scale_zero, pulse_zero, map_one, mul_one,
      one_mul, generator] using! h

end FourierSchur.DuhamelTangent

end
end
