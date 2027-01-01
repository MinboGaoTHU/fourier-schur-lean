import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.RowOperations.RowRecursionPathRead
import FourierSchur.Hecke.InitialState
import FourierSchur.Synthesis.DenseLibrary
import FourierSchur.Interactions.PriceChecked
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.HarmonicAnalysis.HaarPolyWeight
import FourierSchur.HarmonicAnalysis.HaarBound
import FourierSchur.TensorPowers.ControlledTransform
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.QueryCircuits.QueryKeyCost
import FourierSchur.CircuitPrimitives.CBuildPadding
import FourierSchur.RowOperations.RowCutBound
import FourierSchur.RowOperations.RowRecursionSplitLength
import FourierSchur.Encodings.RectCorner

-- Discrete Gaussian Main Load
section

/-! One physical threshold test and its adjoint load amplitudes by
averaging over a fresh binary draw. No register is traced out. -/
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 3600
noncomputable section
namespace FourierSchur.DiscreteGaussianMain
open Model Model.Generation SmallUniform SmallReflectionTM
open SmallEraseTM (parameters)
open NandCompiler (zeros ket)
open EffectiveLibraryBits
open Control (flat place)
open BinaryQFT (transform)
open scoped InnerProductSpace
variable {n t a p : ℕ}

theorem plus_fast {u v : ℕ → ℕ} (hu : Fast u) (hv : Fast v) : Fast (fun q => u q + v q) :=
  EffectiveLibraryBinary.nat_add.comp (hu.pair hv)

def raw (C : Circuit n) (D : Circuit (n+t+(1+a))) :=
  place (flat (n+t) (1+a)) (place (flat n t) C ++ draw n t) ++
  reflect false D ++
  place (flat (n+t) (1+a)) (SchurControl.carry n (dagger (transform t)))

theorem raw_cost (C : Circuit n) (D : Circuit (n+t+(1+a))) :
    (raw C D).length ≤ C.length + 2*(t^2+t) + (2*D.length+1) := by
  rw [raw,List.length_append,List.length_append,Control.place_length,Control.place_length,
    List.length_append,Control.place_length,reflect_length,draw,SchurControl.length,
    SchurControl.length,dagger_cost]
  have := BinaryQFT.transform_cost t
  omega

theorem flat_run (t : ℕ) (C : Circuit n) (x : Space n) :
    run (place (flat n t) C) (clean n t x) = clean n t (run C x) :=
  CountLayout.active _ _ _

theorem raw_run (C : Circuit n) {D : Circuit (n+t+(1+a))} {f : Bits (n+t) → Bool}
    (hd : Sets f D) (x : Space n) :
    run (raw C D) (clean (n+t) (1+a) (clean n t x)) =
      clean (n+t) (1+a) (mixer f (clean n t (run C x))) := by
  rw [raw,run_append,run_append,flat_run,run_append,flat_run,reflect_run false hd,flat_run]
  rfl

theorem fit (n t a : ℕ) : n+t+(1+a) ≤ n+(t+a+1) := by omega

def prepare (C : Circuit n) (D : Circuit (n+t+(1+a))) : Circuit (n+(t+a+1)) :=
  widen (fit n t a) (raw C D)

theorem prepare_cost (C : Circuit n) (D : Circuit (n+t+(1+a))) :
    (prepare C D).length ≤ C.length + 2*(t^2+t) + (2*D.length+1) := by
  rw [prepare,widen_length]
  exact raw_cost C D

theorem regroup (x : Space n) (t a : ℕ) :
    clean n (t+a+1) x = ReachPad (fit n t a) (clean (n+t) (1+a) (clean n t x)) := by
  rw [← ReachPad_add,← ReachPad_add,← ReachPad_add,ReachPad_comp,ReachPad_comp]

theorem signal_at (A : Circuit (n+t)) (x : Bits n) :
    signal A x = ⟪clean n t (ket x), run A (ket (zeros (n+t)))⟫_ℂ := by
  rw [signal,Control.split_pack,NandCompiler.clean_ket]
  exact (ExactThree.ket_inner _ _).symm

theorem physical_mean (C : Circuit n) {D : Circuit (n+t+(1+a))}
    {f : Bits (n+t) → Bool} (hd : Sets f D) (x : Bits n) :
    signal (prepare C D) x = run C (ket (zeros n)) x * average f x := by
  have he : ket (zeros (n+(t+a+1))) = clean n (t+a+1) (ket (zeros n)) :=
    (GridGroverInput.padded_zero _ _).symm
  rw [signal_at,he,regroup,regroup,prepare,widen_run,raw_run C hd,
    LinearIsometry.inner_map_map,LinearIsometry.inner_map_map,← mean]
  rw [Control.split_pack,NandCompiler.clean_ket]
  exact ExactThree.ket_inner _ _

variable {u v w : ℕ → ℕ}

theorem uniform_prepare {C : ∀ q, Circuit (u q)} {D : ∀ q, Circuit (u q+v q+(1+w q))}
    (hu : Fast u) (hv : Fast v) (hw : Fast w) (hc : Uniform parameters u C)
    (hd : Uniform parameters (fun q => u q+v q+(1+w q)) D) :
    Uniform parameters (fun q => u q+(v q+w q+1))
      (fun q => prepare (C q) (D q)) := by
  have hg := uniform_reindex SmallEraseTM.uniform_binary hv
  have h₁ := plus_fast hu hv
  have h₂ := plus_fast h₁ (plus_fast (fast_const 1) hw)
  have hb := TMAdjoint.uniform_append (SmallEraseTM.uniform_flat hc v h₁)
    (carry_uniform hg hu)
  have ha := TMAdjoint.uniform_append
    (TMAdjoint.uniform_append (SmallEraseTM.uniform_flat hb _ h₂)
      (uniform_reflect false h₁ hw hd))
    (SmallEraseTM.uniform_flat (carry_uniform (TMAdjoint.uniform_dagger hg) hu) _ h₂)
  exact widen_uniform ha (plus_fast hu (plus_fast (plus_fast hv hw) (fast_const 1)))
    (fun q => fit _ _ _)

theorem threshold_mean {D : Circuit (n+t+(1+a))} {k : Bits n → ℕ}
    (hd : Sets (below k t) D) (x : Bits n) (hx : k x ≤ 2^t) :
    signal (prepare (transform n) D) x =
      FlagFourier.coeff n * ((2*k x - (2:ℂ)^t) / (2:ℂ)^t) := by
  rw [physical_mean _ hd,below_mean _ _ hx]
  exact congrArg (fun z => z * _) (FlagFourier.transform_zero x)

end FourierSchur.DiscreteGaussianMain

end
end

-- Small Uniform Logic
section

/-! # Concrete reversible gates and the controlled square root used by their printers -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

def bitNot (i : Fin n) := localGate (oneWire i) (.inl rfl) (perm (flipPerm 0))
def controlNot (i j : Fin n) (h : i ≠ j) := localGate (pair i j h) (.inr rfl) (perm cx)

theorem bitNot_action (i : Fin n) (b : Bits n) :
    (bitNot i).act (basis b) = basis (flipAt i b) := by
  let e := BinaryQFT.localLayout (oneWire i)
  have h : e (.inl 0) = i := layout_active _ _
  have hh := split_flip e 0 b
  rw [h] at hh
  exact extend_perm e (flipPerm 0) b (flipAt i b) hh

theorem controlNot_action (i j : Fin n) (h : i ≠ j) (b : Bits n) :
    (controlNot i j h).act (basis b) = if b i then basis (flipAt j b) else basis b := by
  let e := BinaryQFT.localLayout (pair i j h)
  have h₀ : e (.inl 0) = i := layout_active _ _
  have h₁ : e (.inl 1) = j := layout_active _ _
  change extend e (perm cx) (basis b) = _
  simpa only [controlled,apply_ite basis] using lift_control e i j h₀ h₁ b

theorem cx_twice (x : Space 2) : perm cx (perm cx x) = x := by
  apply PiLp.ext
  intro z
  change x (controlled 0 1 (controlled 0 1 z)) = x z
  rw [controlled_twice 0 1 (by decide)]

def rootX : UnitaryOn 2 := (square_root (perm cx) cx_twice).choose
def rootXBack : UnitaryOn 2 := rootX.trans (perm cx)

theorem rootX_eq (v : Space 2) : rootX v = α • v + β • perm cx v :=
  (square_root (perm cx) cx_twice).choose_spec.1 v

theorem rootXBack_eq (v : Space 2) : rootXBack v = β • v + α • perm cx v := by
  rw [show rootXBack v = perm cx (rootX v) from rfl,rootX_eq,map_add,map_smul,map_smul,
    cx_twice,add_comm]

def ctrlV (i j : Fin n) (h : i ≠ j) := localGate (pair i j h) (.inr rfl) rootX
def ctrlVBack (i j : Fin n) (h : i ≠ j) := localGate (pair i j h) (.inr rfl) rootXBack

theorem ctrlV_action (i j : Fin n) (h : i ≠ j) (b : Bits n) :
    (ctrlV i j h).act (basis b) =
      if b i then α • basis b + β • basis (flipAt j b) else basis b := by
  let e := BinaryQFT.localLayout (pair i j h)
  have h₀ : e (.inl 0) = i := layout_active _ _
  have h₁ : e (.inl 1) = j := layout_active _ _
  change extend e rootX (basis b) = _
  rw [extend_root e rootX (perm cx) rootX_eq,lift_control e i j h₀ h₁,controlled]
  split
  · rfl
  · rw [← add_smul,coeff_add,one_smul]

theorem ctrlVBack_action (i j : Fin n) (h : i ≠ j) (b : Bits n) :
    (ctrlVBack i j h).act (basis b) =
      if b i then β • basis b + α • basis (flipAt j b) else basis b := by
  let e := BinaryQFT.localLayout (pair i j h)
  have h₀ : e (.inl 0) = i := layout_active _ _
  have h₁ : e (.inl 1) = j := layout_active _ _
  have hext (x : Space n) : extend e rootXBack x = β • x + α • extend e (perm cx) x := by
    apply (split e).injective
    apply PiLp.ext
    intro r
    rw [map_add,map_smul,map_smul,PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,
      extend_block,extend_block,rootXBack_eq]
  change extend e rootXBack (basis b) = _
  rw [hext,lift_control e i j h₀ h₁,controlled]
  split
  · rfl
  · rw [← add_smul,add_comm β,coeff_add,one_smul]

def triple (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Circuit n :=
  [ctrlV j k hjk,controlNot i j hij,ctrlVBack j k hjk,controlNot i j hij,ctrlV i k hik]

theorem triple_action (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (b : Bits n) :
    run (triple i j k hij hik hjk) (ket b) = ket (Function.update b k (b k ^^ (b i && b j))) := by
  change run _ (basis b) = basis _
  simp only [triple,run,LinearIsometryEquiv.trans_apply]
  cases hi : b i <;> cases hj : b j <;>
    simp [-smul_add,ctrlV_action,ctrlVBack_action,controlNot_action,hi,hj,
      flip_other hij,flip_other hik,flip_other hjk,flip_same,flip_twice,flip_comm hjk,
      cancel_forward,cancel_backward,twice]
  rfl

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Acts Carry
section

/-! Transporting the very same list through a spectator register, including
entangled spectators and a different number of clean input/output wires. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
noncomputable section
namespace FourierSchur.InteractionLayerNext.PortAction
open Model Control RectShift GridFlagAux ShuffleLift
open scoped Classical
variable {X Y : Type} {n m t N P : ℕ} {ε : ℝ}
    {x : X → Space n} {y : X → Space m} {c : Circuit N}

theorem reindex (h : PortAction c x y ε) (f : Y → X) :
    PortAction c (x ∘ f) (y ∘ f) ε := by
  obtain ⟨hn,hm,he⟩ := h
  exact ⟨hn,hm,fun I _ g a => he I (f ∘ g) a⟩

theorem superpose (h : PortAction c x y ε) {J : Y → Type} [∀ j, Fintype (J j)]
    (e : ∀ j, J j → X) (b : ∀ j, J j → ℂ) :
    PortAction c (fun j => ∑ u, b j u • x (e j u)) (fun j => ∑ u, b j u • y (e j u)) ε := by
  obtain ⟨hn,hm,he⟩ := h
  refine ⟨hn,hm,?_⟩
  intro I inst f a
  simpa only [Fintype.sum_sigma,Finset.smul_sum,smul_smul] using
    he (Σ i, J (f i)) (fun t => e (f t.1) t.2) (fun t => a t.1 * b (f t.1) t.2)

theorem carry (h : PortAction c x y ε) (he : 0 ≤ ε) (b : X → Bits t) :
    PortAction (SchurControl.carry t c)
      (fun i => front (b i) (x i)) (fun i => front (b i) (y i)) ε := by
  have hi := h.move
  obtain ⟨hn,hm,hc⟩ := h
  refine ⟨Nat.add_le_add_left hn t,Nat.add_le_add_left hm t,?_⟩
  intro I inst f a
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [front]
    rw [norm_slots,norm_slots]
    exact Finset.sum_congr rfl (fun j _ => congrArg (· ^ 2) (hi.iso f (keep (b ∘ f) a j)))
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg he (norm_nonneg _))).mp
    simp only [SchurControl.carry,front,map_sum,map_smul,Reach.pad_front hn,Reach.pad_front hm,
      slot_run,← Finset.sum_sub_distrib,← smul_sub,← map_sub]
    rw [norm_slots,mul_pow,norm_slots,Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hh := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg he (norm_nonneg _))).mpr
      (hc I f (keep (b ∘ f) a j)).2
    simpa only [map_sum,map_smul,smul_sub,Finset.sum_sub_distrib,mul_pow,Function.comp_def]
      using hh

theorem block (h : PortAction c x y ε) (he : 0 ≤ ε) (b : X → Bits t)
    (hp : t+N ≤ P) :
    PortAction (SmallUniform.block t hp c)
      (fun i => front (b i) (x i)) (fun i => front (b i) (y i)) ε :=
  (h.carry he b).pad hp

end FourierSchur.InteractionLayerNext.PortAction

end
end

-- Row Recursion Length Port
section

/-! Algorithm 5.2. Coherently insert the original clock at the real
AppendPort boundary, while keeping both encoded upper words untouched. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionLength
open AppendInsert AppendRoute BitCircuit RoutingCircuit Model RectShift NandCompiler
open RowRecursion (blockOf block_code lowerClock initial start)
open AlphabetMask (Pair)
open RectMiddle (front_smul front_sum)
open RowCut (Words)
variable {M r d h w : ℕ}

abbrev Basis (M r d h w : ℕ) :=
  Σ x : Source M r d h w, Pair (restrict r d h x).1.val (r+d)

def blocks (hu : 1 ≤ r+d) (z : Basis M r d h w) :=
  (blockOf hu ⟨(restrict r d h z.1).1,z.2.1⟩,
   blockOf hu ⟨(restrict r d h z.1).1,z.2.2⟩)

def original (hu : 1 ≤ r+d) (z : Basis M r d h w) :=
  (lowerReg (key (r+d) z.1),blocks hu z)

def clocked (hu : 1 ≤ r+d) (z : Basis M r d h w) :=
  (lowerClock (key (r+d) z.1),blocks hu z)

theorem forward (hu : 1 ≤ r+d) :
    From (original (M:=M) (h:=h) (w:=w) hu) (clocked hu) (price M) := by
  have s := From.self (original (M:=M) (h:=h) (w:=w) hu)
  have k : From (original (M:=M) (h:=h) (w:=w) hu) (fun z => z.1.1) (price M) :=
    count s.snd.fst.fst s.fst.fst (fun z => total z.1 false)
  exact (k.pair s.fst).pair s.snd

theorem backward (hu : 1 ≤ r+d) :
    From (clocked (M:=M) (h:=h) (w:=w) hu) (original hu) 0 := by
  have s := From.self (clocked (M:=M) (h:=h) (w:=w) hu)
  exact s.fst.snd.pair s.snd

def cost (M : ℕ) := 16000*M*(Nat.clog 2 (M+1)+1)^2

theorem basis (hu : 1 ≤ r+d) (hn : r+d ≤ 2*M) (h w : ℕ) :
    Reach (fun z : Basis M r d h w => ket (code (original hu z)))
      (fun z => ket (code (clocked hu z))) (cost M) := by
  refine (Reach.of_from (forward hu) (backward hu)).mono ?_
  simp only [Bus,Reg,RowRecursion.Block,width_product,width_function,Fintype.card_fin]
  let L := Nat.clog 2 (M+1)+1
  have hs : size M ≤ L := size_le _
  have ha : Nat.clog 2 (r+d) ≤ L :=
    (Nat.clog_mono_right _ (by omega : r+d ≤ 2*M+1)).trans hs
  have hl : Nat.clog 2 (M+1) < L := Nat.lt_succ_self _
  have hl' : L ≤ L^2 := Nat.le_self_pow (by decide) _
  have hk := Nat.le_mul_of_pos_left (L^2) (show 0 < M by omega)
  have hx := Nat.mul_le_mul_left M (ha.trans hl')
  have hy := Nat.mul_le_mul_left M (hs.trans hl')
  change 192 * (price M + 0) +
    3*((M*size M + M*size M +
      ((Nat.clog 2 (M+1) + CosetCode.n M (r+d)) + (Nat.clog 2 (M+1) + CosetCode.n M (r+d)))) +
      (Nat.clog 2 (M+1) + (M*size M + M*size M) +
      ((Nat.clog 2 (M+1) + CosetCode.n M (r+d)) + (Nat.clog 2 (M+1) + CosetCode.n M (r+d))))) ≤ _
  rw [show CosetCode.n M (r+d) = M * Nat.clog 2 (r+d) from ShuffleCost.word_width _ _]
  unfold price cost
  rw [Nat.mul_assoc 16000 M, Nat.mul_left_comm M 40]
  unfold L at hk hx hy hl hl'
  omega

def before (hu : 1 ≤ r+d) (t : ℝ) (x : Source M r d h w) :=
  front (AppendPort.lower r d h x) (AppendPort.column hu t (restrict r d h x))

theorem columns (hu : 1 ≤ r+d) (hn : r+d ≤ 2*M) (h w : ℕ) (t : ℝ) :
    Reach (before (M:=M) (h:=h) (w:=w) hu t) (initial hu t) (cost M) := by
  obtain ⟨N,hx,hy,hw,hw',c,hc,he⟩ := basis hu hn h w
  refine ⟨N,hx,hy,hw,hw',c,hc,?_⟩
  intro x
  simp only [before,initial,AppendPort.lower,AppendPort.column,front_sum,front_smul,front_ket,map_sum,map_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hh := he ⟨x,i,j⟩
  simp only [original,clocked,blocks,HodgeLift.code_prod,block_code] at hh
  rw [hh]

theorem port (hu : 1 ≤ r+d) (hn : r+d ≤ 2*M) (h w : ℕ) :
    Move (fun x : Source M r d h w =>
      front (AppendPort.lower r d h x)
        (RectEncoder.output hu (AppendPort.label (restrict r d h x))))
      (initial hu 1) (cost M) 0 :=
  exact_move (columns hu hn h w 1)

def unclocked (hu : 1 ≤ r+d) (t : ℝ) (ψ : Words (Source M r d h w)) :=
  ∑ x, ψ x • before hu t x

theorem lift (hu : 1 ≤ r+d) (hn : r+d ≤ 2*M) (h w : ℕ) (t : ℝ) :
    Reach (unclocked (M:=M) (h:=h) (w:=w) hu t) (start hu t) (cost M) := by
  obtain ⟨N,hx,hy,hw,hw',c,hc,he⟩ := columns hu hn h w t
  refine ⟨N,hx,hy,hw,hw',c,hc,?_⟩
  intro ψ
  simp only [unclocked,start,map_sum,map_smul,he]

theorem extension_entry (hu : 1 ≤ r+d) (hn : r+d ≤ 2*M) (h w : ℕ) :
    Reach (fun ψ : Words (Source M r d h w) => ∑ x, ψ x •
      front (AppendPort.lower r d h x)
        (RectEncoder.output hu (AppendPort.label (restrict r d h x))))
      (start hu 1) (cost M) :=
  lift hu hn h w 1

end FourierSchur.RowRecursionLength

end
end

-- Row Recursion Norm
section

/-! Algorithm 5.2. The physical input is isometric on arbitrary coherent
superpositions. The retained register is an isometric encoding of the
width projection, so the boundary decoder pays at most the input norm. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursion
open Model NandCompiler AppendInsert RowRecursionBoundary
open CutLaw (act)
open RowCut (Words)
variable {M r d h w v : ℕ} {t : ℝ}

theorem raw_inj (hd : 2 ≤ d) (hc : r+d ≤ 2*M) :
    Function.Injective (rawBits (M:=M) (r:=r) (d:=d) (by omega)) := by
  intro i j e
  simp only [rawBits,Fisher.join_eq] at e
  exact unpack_inj hc (Prod.ext (BitCircuit.Encoding.inj e.1) (wire_inj hd e.2))

theorem input_norm (hd : 2 ≤ d) (hc : r+d ≤ 2*M) (ht : 0 < t)
    (ψ : Words (Source M r d h w)) :
    ‖input (by omega) t ψ‖ = ‖ψ‖ := by
  rw [input,lift_norm _ (raw_inj hd hc),← pre_words ht,
    iso_norm _ (upperEncoder_iso ht ..),before_norm ht]

theorem start_norm (hd : 2 ≤ d) (hc : r+d ≤ 2*M) (ht : 0 < t)
    (ψ : Words (Source M r d h w)) :
    ‖start (by omega) t ψ‖ = ‖ψ‖ := by
  obtain ⟨N,hx,hy,_,_,c,_,he⟩ := split_exact hd hc ht h w
  rw [← (ReachPad hx).norm_map,← (run c).norm_map,he ψ,
    (ReachPad hy).norm_map,input_norm hd hc ht]

theorem packed_norm_eq (hd : 2 ≤ d) (hc : r+d ≤ 2*M) (ht : 0 < t)
    (v : ℕ) (ψ : Words (Source M r d h w)) :
    ‖packed (by omega) t v ψ‖ = ‖preGood M w r d h v t ψ‖ := by
  rw [packed,lift_norm _ (raw_inj hd hc),iso_norm _ (upperEncoder_iso ht ..)]

theorem packed_norm (hd : 2 ≤ d) (hc : r+d ≤ 2*M) (ht : 0 < t)
    (v : ℕ) (ψ : Words (Source M r d h w)) :
    ‖packed (by omega) t v ψ‖ ≤ ‖ψ‖ := by
  have htrue : project (fun _ => True) (before M w r d h t) = before M w r d h t := by
    ext i j
    simp [project]
  have hz := project_mono (fun i => preWidth i ≤ v) (fun _ => True)
    (fun _ _ => trivial) (before M w r d h t) ψ
  rw [htrue,before_norm ht] at hz
  rw [packed_norm_eq hd hc ht]
  exact hz

end FourierSchur.RowRecursion

end
end

-- Row Recursion Wire
section

/-! Move the actual trailing test bit past the decoder scratch space.
The incoming fields are parenthesized as in the clock-and-mask circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursion
open Model NandCompiler Control ShuffleLift
open RowRecursionBoundary (branches)
variable {a b n N : ℕ}

theorem assoc_bit (x : Bits a) (y : Bits b) (z : Bits 1) :
    ReachPad (show a+(b+1) ≤ a+b+1 by omega) (ket (join x (join y z))) =
      slot (flat (a+b) 1) z (ket (join x y)) := by
  rw [ReachPad_ket,slot_ket]
  apply congrArg ket
  change _ = join (join x y) z
  apply bits_ext
  · intro i
    rw [join_left,dif_pos (show (left (a+b) 1 i).val < a+(b+1) by change i.val < _; omega)]
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Layout (a+b) a b).surjective i
    cases j with
    | inl j => exact (join_left x (join y z) j).trans (join_left x y j).symm
    | inr j =>
      exact (join_right x (join y z) (left b 1 j)).trans
        ((join_left y z j).trans (join_right x y j).symm)
  · intro i
    rw [join_right,dif_pos (show (right (a+b) 1 i).val < a+(b+1) by change a+b+i.val < _; omega)]
    have f : (⟨(right (a+b) 1 i).val,by change a+b+i.val < a+(b+1); omega⟩ : Fin (a+(b+1))) =
        right a (b+1) (right b 1 i) := Fin.ext (Nat.add_assoc _ _ _)
    rw [f,join_right,join_right]

theorem route_last (h : n ≤ N) :
    ∃ s : Circuit (N+1), s.length ≤ 1 ∧ ∀ z : Bits 1, ∀ x : Space n,
      run s (ReachPad (Nat.add_le_add_right h 1) (slot (flat n 1) z x)) =
        slot (flat N 1) z (ReachPad h x) := by
  let p : Fin (N+1) := ⟨n,by omega⟩
  let q : Fin (N+1) := ⟨N,by omega⟩
  obtain ⟨s,hc,e⟩ := Reach.transpose_wire p q
  refine ⟨s,hc,?_⟩
  intro z x
  have base (y : Bits n) :
      run s (ReachPad (Nat.add_le_add_right h 1) (slot (flat n 1) z (ket y))) =
        slot (flat N 1) z (ReachPad h (ket y)) := by
    rw [slot_ket,ReachPad_ket,e,ReachPad_ket,slot_ket]
    apply congrArg ket
    change (fun i : Fin (N+1) => if hi : i.val < n+1 then join y z ⟨i,hi⟩ else false)
      ∘ Equiv.swap p q = join (fun i : Fin N => if hi : i.val < n then y ⟨i,hi⟩ else false) z
    apply bits_ext
    · intro i
      rw [join_left,Function.comp_apply]
      by_cases hp : i.val = n
      · have hy : left N 1 i = p := Fin.ext hp
        rw [hy,Equiv.swap_apply_left,dif_neg (show ¬ q.val < n+1 by
          change ¬ N < n+1; omega),dif_neg (by omega)]
      · have e₁ : left N 1 i ≠ p := fun h => hp (congrArg Fin.val h)
        have e₂ : left N 1 i ≠ q := fun h => i.isLt.ne (congrArg Fin.val h)
        rw [Equiv.swap_apply_of_ne_of_ne e₁ e₂]
        change (if hi : i.val < n+1 then join y z ⟨i.val,hi⟩ else false) = _
        by_cases hi : i.val < n
        · rw [dif_pos (by omega),dif_pos hi]
          exact join_left y z ⟨i.val,hi⟩
        · rw [dif_neg (by omega),dif_neg hi]
    · intro i
      have hi : right N 1 i = q := Fin.ext (show N+i.val = N by omega)
      rw [join_right,Function.comp_apply,hi,Equiv.swap_apply_right,
        dif_pos (show p.val < n+1 by exact Nat.lt_succ_self _)]
      have hz : (⟨p.val,Nat.lt_succ_self _⟩ : Fin (n+1)) = right n 1 i :=
        Fin.ext (show n = n+i.val by omega)
      rw [hz,join_right]
  rw [← expand x]
  simp only [map_sum,map_smul,base]

theorem empty_last (x : Space n) :
    branches x 0 = ReachPad (Nat.le_add_right n 1) x := by
  rw [branches,map_zero,add_zero,ReachPad_add,← expand x]
  simp only [map_sum,map_smul,slot_ket,clean_ket]
  rfl

end FourierSchur.RowRecursion

end
end

-- Recursion Node Split
section

/-! Algorithm 5.1, line 16. Split the physical tableau input of a node
into a pair of sparse lower paths and the actual rectangular input of
the upper child, at capacity min M ((r+d)*w). -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNodeSplit
open Model BitCircuit NandCompiler
open AppendInsert (Source Bus restrict key lowerReg)
open AppendRoute (fee paths Reg size)
open AppendPort (lower label resize)
open RowRecursionChild (cap fits)
variable {M r d h w : ℕ}

/-- Exchange two complete buses, charging their padding wires. -/
theorem exchange {X : Type} (a b : X → Bus M) :
    Reach (fun x => ket (code (a x,b x)))
      (fun x => ket (join (code (b x)) (code (a x)))) (fee M) := by
  let n := width (Bus M)
  have hc : n+n ≤ fee M := by
    have hb := AppendRoute.bill_le M
    simp only [n,Reg,width_product,width_function,Fintype.card_fin]
    change M*size M + M*size M + (M*size M + M*size M) ≤ _
    omega
  obtain ⟨c,hc',he⟩ := Reach.swap n n
  refine ⟨n+n,le_rfl,le_rfl,Nat.le_add_right _ _,Nat.le_add_right _ _,c,hc'.trans hc,?_⟩
  intro x
  change run c (ReachPad (le_refl (n+n)) (ket (code (a x,b x)))) =
    ReachPad (le_refl (n+n)) (ket (join (code (b x)) (code (a x))))
  rw [HodgeLift.code_prod,ReachPad_self]
  exact he (code (a x)) (code (b x))

theorem split (hu : 2 ≤ r+d) (hs : r+(d+h) ≤ 2*M) (w : ℕ) :
    Reach (fun x : Source M r d h w => ket (RectEncoder.input (label x)))
      (fun x => ket (join (lower r d h x)
        (RectEncoder.input (resize (restrict r d h x) (fits _)))))
      (4 * fee M) := by
  have hm : 1 ≤ M := by omega
  have hn : cap M (r+d) w ≤ M := min_le_left _ _
  have f := (RowRecursionPath.pack w (by omega : 2 ≤ r+(d+h)) hs le_rfl).reindex
    (fun x : Source M r d h w => ⟨x,Nat.le_of_lt_succ x.1.isLt⟩)
  have a := AppendInsert.split_rows (r:=r) (d:=d) (h:=h) hm hs w
  have b := exchange (fun x : Source M r d h w => paths M (restrict r d h x).2.val)
    (fun x => lowerReg (key (r+d) x))
  have c := RowRecursionPath.unpack hu (by omega : r+d ≤ 2*M) hn
    (restrict r d h (M:=M) (w:=w)) (fun _ => fits _) (lower r d h)
  refine (((f.trans a).trans b).trans c).mono ?_
  have h₁ := RowRecursionPath.fee_le hm (le_refl M) (r+(d+h))
  have h₂ := RowRecursionPath.fee_le hm hn (r+d)
  omega

end FourierSchur.RecursionNodeSplit

end
end

-- Row Halving
section

/-! Algorithm 5.3. All alphabets use one set of narrow tableau coefficients.
The equalities are on the physical paired-word registers, including both
length fields and the padded cells. No projection or normalization loss is
charged when the alphabet changes. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.RowHalving
open Model NandCompiler HalfRoute HalfOverlap
open InitLaunch (Domain)
open InitPromise (coeff)
open HalfPhysical (state)
open CutWidthProjection (Inputs Input)
open HeckeEncoding (Labels)
open InitCoherent (Length)
variable {M d r v : ℕ} {t g δ : ℝ}

def liftLabel (hr : r ≤ d) (p : Inputs M r v) : Inputs M d v :=
  ⟨p.1,InitHalving.jump hr p.2.val,p.2.property⟩

def amplitude (x : Domain M r v) (p : Inputs M r v) : ℂ :=
  coeff r x.val ⟨p.1,p.2.val⟩

/-- The coefficient identity before summing the kets, with no real-parameter
or width assumption on the word pair. -/
theorem at_pair (hr : r ≤ d) (t : ℝ) (x : Domain M r v)
    (i : Length M) (z : AlphabetMask.Pair i.val d) :
    (image M hr t *ᵥ coeff r x.val) ⟨i,z⟩ =
      ∑ p : Input i.val r v, amplitude x ⟨i,p⟩ *
        HeckeFactor.encode i.val d t z (InitHalving.jump hr p.val) := by
  rw [image,Coherent.block_action]
  symm
  refine Fintype.sum_of_injective
    (fun p : Input i.val r v => p.val) Subtype.val_injective _ _ ?_ ?_
  · intro p hp
    have h : v < Tableaux.width p.1.val := lt_of_not_ge (fun h => hp ⟨⟨p,h⟩,rfl⟩)
    rw [InitPromise.narrow x.property ⟨i,p⟩ h,mul_zero]
  · intro p
    rw [mul_comm]
    rfl

theorem state_columns (hd : 2 ≤ d) (hr : r ≤ d) (t : ℝ) (x : Domain M r v) :
    state hd hr t x =
      ∑ p : Inputs M r v, amplitude x p •
        AppendPort.column (by omega : 1 ≤ d) t (liftLabel hr p) := by
  rw [state,SignPost.load_eq,Fintype.sum_sigma,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  simp only [at_pair,HalfRoute.enc_apply,Finset.sum_smul]
  conv_lhs =>
    enter [2,z]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp only [AppendPort.column,liftLabel,RectOne.variableWord,dif_pos hd,
    Finset.smul_sum,smul_smul]
  rfl

theorem state_one (hd : 2 ≤ d) (hr : r ≤ d) (x : Domain M r v) :
    state hd hr 1 x =
      ∑ p : Inputs M r v, amplitude x p •
        RectEncoder.output (by omega : 1 ≤ d) (AppendPort.label (liftLabel hr p)) := by
  rw [state_columns,AppendPort.column_one]

theorem state_norm (hd : 2 ≤ d) (hr : r ≤ d) (ht : 0 < t) (x : Domain M r v) :
    ‖state hd hr t x‖ = 1 := by
  rw [state, Coherent.load_norm, Orthogonality.norm_mulVec _ (image_iso M hr ht),
    InitPromise.norm x.property]

/-- Transfer the *same* change circuit to all length-coherent input vectors
and its dagger to their images. -/
theorem change (hd : 2 ≤ d) (hr : r ≤ d)
    (hc : AppendPort.Change M d v (by omega) t g δ) :
    Routed (fun x : Domain M r v => state hd hr 1 x) (state hd hr t) g δ := by
  obtain ⟨N,hn,hm,c,hc',he⟩ := hc.circuit
  refine ⟨N,hn,hm,c,hc',?_⟩
  intro x
  have e := he (liftLabel (M:=M) (v:=v) hr) (amplitude x)
  rw [← state_one hd hr x,← state_columns hd hr t x,state_norm hd hr zero_lt_one,mul_one] at e
  exact e

theorem change_both (hd : 2 ≤ d) (hr : r ≤ d)
    (hc : AppendPort.Change M d v (by omega) t g δ) :
    RoutedBoth (fun x : Domain M r v => state hd hr 1 x) (state hd hr t) g δ :=
  (change hd hr hc).both

end FourierSchur.RowHalving

end
end

-- Haar Expand Series
section

/-! # Appendix H.3. Coefficients of the full matrix Heisenberg evolution -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.HaarExpand
open HaarLoops HaarPulse Finset
open scoped Classical

variable {k l g r : ℕ}

/-- Coefficient of tⁿ in the formal action of exp(itH) on a matrix. -/
def heisenbergCoeff (p : Pulse g r) (M : Form k l g r) (n : ℕ) : Form k l g r :=
  (Complex.I ^ n / (n.factorial : ℂ)) •
    (HaarPulse.ad (Matrix.scalar _ (p.H k l)) ^ n) M

theorem heisenberg_zero (p : Pulse g r) (M : Form k l g r) :
    heisenbergCoeff p M 0 = M := by
  simp [heisenbergCoeff]

theorem data_coeff (k l : ℕ) (p : Pulse g r) (n : ℕ) :
    heisenbergCoeff p (T' k l p) n =
      (Complex.I ^ n / (n.factorial : ℂ)) •
      ∑ m ∈ antidiagonal n, n.choose m.1 •
        ((-Z k l p)^m.1 * (T' k l p * Z k l p ^ m.2)) := by
  unfold heisenbergCoeff
  congr 1
  refine matrix_expansion (H := p.H k l) (Z := Z k l p) (X := T' k l p)
    (fun i j => p.fixed_Z k l (letterIndex i) (letterIndex j)) ?_ n
  intro i j
  refine (p.data_deriv k l (letterIndex i) (letterIndex j)).trans ?_
  rw [Collective.compose,Collective.compose,← (alphabet g r).sum_comp,
    ← (alphabet g r).sum_comp]
  rfl

/-- Formal integration for either set orientation, including the constant
and the normalization 1/(n+1). -/
theorem field_coeff (k l : ℕ) (p : Pulse g r) (q t h : Bool) (n : ℕ) :
    heisenbergCoeff p (fieldForm k l g r q t h) (n+1) =
      (((n:ℂ)+1)⁻¹ * Complex.I * fieldCoeff p q t h) •
      ((setProj g r (rowSet t)).lift k l *
        pinchForm (heisenbergCoeff p (T' k l p) n) *
        (setProj g r (colSet t)).lift k l) := by
  apply Matrix.ext
  intro x y
  have hd := congrArg (fun M : Form k l g r => M x y) (field_derivative_exact k l p q t h)
  change HaarPulse.ad (p.H k l) (fieldForm k l g r q t h x y) =
    (fieldCoeff p q t h • ((setProj g r (rowSet t)).lift k l * pinchForm (T' k l p) *
      (setProj g r (colSet t)).lift k l)) x y at hd
  rw [Matrix.smul_apply,compressed_entry] at hd
  rw [heisenbergCoeff,Matrix.smul_apply,scalar_iterate,pow_succ (HaarPulse.ad _),
    Module.End.mul_apply,hd,map_smul,Matrix.smul_apply,compressed_entry]
  by_cases hx : blockOK false t (x.1,y.1) ∧ x.2.1 = y.2.1
  · rw [if_pos hx,if_pos hx,heisenbergCoeff,Matrix.smul_apply,scalar_iterate,smul_smul,smul_smul]
    congr 1
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
    ring
  · simp [hx]

/-- The positive-degree coefficients vanish for every stationary field. -/
theorem stationary_coeff (k l : ℕ) (p : Pulse g r) (q t h : Bool)
    (hfixed : p.momentum = q ∨ h ≠ p.array) (n : ℕ) :
    heisenbergCoeff p (fieldForm k l g r q t h) (n+1) = 0 := by
  have hz : fieldCoeff p q t h = 0 := by
    rcases hfixed with he|he <;> simp [fieldCoeff,he]
  rw [field_coeff,hz,mul_zero,zero_smul]

end FourierSchur.HaarExpand

end
end

-- Query Narrow Query
section

/-! # The gate and digit counts for a controlled query to the full operator S -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.QuerySegmentsLayer
open QuerySegmentsRows QueryPulseThreshold QuerySegmentsBank QueryPulse
open QueryPhysical PrefixCoordinates Model
open TwoGroupsCoherent (family)

variable {J X : Type} [Fintype J] [Nonempty J] {n k d w L r M D G R t : ℕ}
  [Nonempty (Fin d)] {A C δ : ℝ} {lib : Library}
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

theorem narrow_query (hA : 0 ≤ A) (hC : 1 ≤ C) (hL : threshold (A+6) C r ≤ L)
    (hk : 0 < k) (hkM : k ≤ M) (hM : (M:ℝ) ≤ Real.exp (C*L)) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (h : J → ℝ) (hh : ∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r)
    (hB : Bank lib (callBits L (A+6) C r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+6) C r * L)) (ht : 2 ≤ t)
    (hG : G ≤ L^t) (hR : R ≤ L^t) :
    ∃ ys : List (Layer J k d w (QuerySegmentsLayer.bits L 2 r (A+6) (C+1))),
      ys.length ≤ L^6 ∧ (∀ y ∈ ys, Allowed D y.s) ∧
      (∀ y ∈ ys, Valid P X L 2 r (A+6) (C+1) y) ∧
      (∀ j, total ys j = op k d (family k d (h j))) ∧
      ∀ {b f : ℕ}, b ≤ L^t → f ≤ M*L^t →
        (∀ y ∈ ys, Wired P X (callBits L (A+6) C r) M D b f y) →
        ∀ v : X → J → Full k d, (∀ x, ‖pack P (v x)‖ ≤ 1) → (∀ x j, QueryNarrow.Supported w (v x j)) →
          TwoWay (fun x => pack P (v x))
            (fun x => pack P (fun j => op k d (family k d (h j)) (v x j)))
            (M * L^(pulseDegree (A+6) C r + 4*t + 18)) (Real.exp (-A*L)) := by
  have hk' := (Nat.cast_le.mpr hkM).trans hM
  have hd' := (Nat.cast_le.mpr hB.scale).trans hD
  have h₁ : (1:ℝ) ≤ D := by exact_mod_cast hB.letters.trans_le hB.scale
  have hd (j : J) := QueryPulseThreshold.data (k := k) (d := d) (w := w)
    (by linarith : 1 ≤ A+6) hC hL h₁
    (by exact_mod_cast hkM.trans hMD)
    (Nat.cast_le.mpr hB.scale) (Nat.cast_le.mpr hw)
    hD hk' (hh j).1 (hh j).2.1 (hh j).2.2
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hp := precision hL hM hd' (hB.letters.trans_le hB.scale) hδ
  obtain ⟨ys,hn,ha,hv,he,hr⟩ := QueryNarrow.prepare (X:=X) P hk hB.letters
    (by exact_mod_cast hB.letters.trans_le hB.scale : 0 < (D:ℝ)) h
    (fun j => (hd j).1) (hd j₀).2
  refine ⟨ys,hn.trans (QuerySegmentsBudget.rounds_bound hL hk' hd'),ha,hv,he,?_⟩
  intro b f hb hf hi v hv' hw'
  have z := QuerySegmentsLayer.sequence P hB hp hv hi v hv' (hr v hw')
  simp only [he] at z
  exact QuerySegmentsBudget.bill hL hk' hd' hM ht hb hG hR hf
    (both (z.mono (Nat.mul_le_mul_right _ hn)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (Real.exp_pos _).le)))

end FourierSchur.QuerySegmentsLayer

end
end

-- Interaction Layer Evolve Rows
section

/-! Projecting and assembling all the slot and spectator registers as one
simultaneous static circuit. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.InteractionLayerEvolve.Copies
open Model BitCircuit InteractionLayerRoute
variable {X : Type} {n m p : ℕ} {x : X → Bits n} {tag : X → Bits m}
  {u : X → SlotBits p}

theorem rows_build (l : List Slot) (ht : Copies x tag)
    (h : ∀ g ∈ l, Copies x (fun a => u a g)) :
    Copies x (fun a => rows p (u a) (tag a) l) := by
  induction l with
  | nil => exact ht
  | cons g l ih =>
    exact (h g List.mem_cons_self).pair (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

theorem rows_tag (u : X → SlotBits p) (tag : X → Bits m) (l : List Slot) :
    Copies (fun a => rows p (u a) (tag a) l) tag := by
  induction l with
  | nil => exact refl _
  | cons g l ih =>
    exact (snd (fun a => u a g) (fun a => rows p (u a) (tag a) l)).trans ih

theorem rows_get (u : X → SlotBits p) (tag : X → Bits m) {g : Slot} {l : List Slot} (h : g ∈ l) :
    Copies (fun a => rows p (u a) (tag a) l) (fun a => u a g) := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact fst (fun a => u a g) (fun a => rows p (u a) (tag a) l)
    · exact (snd (fun a => u a j) (fun a => rows p (u a) (tag a) l)).trans (ih h)

variable {A B : Type} [Encoding A] [Encoding B]

theorem restrict (h : Copies x tag) {Y : Type} (f : Y → X) :
    Copies (fun a => x (f a)) (fun a => tag (f a)) := by
  intro i
  rcases h i with ⟨j,hj⟩ | ⟨b,hb⟩
  · exact .inl ⟨j,fun a => hj (f a)⟩
  · exact .inr ⟨b,fun a => hb (f a)⟩

theorem prod {f : X → A} {g : X → B}
    (ha : Copies x (fun t => code (f t))) (hb : Copies x (fun t => code (g t))) :
    Copies x (fun t => code (f t,g t)) := by
  simp_rw [HodgeLift.code_prod]
  exact ha.pair hb

theorem back (f : X → A) (g : X → B) :
    Copies (fun t => code (f t,g t)) (fun t => code (g t)) := by
  simp_rw [HodgeLift.code_prod]
  exact snd (fun t => code (f t)) (fun t => code (g t))

theorem head_const (a : A) {f : X → B} (h : Copies x (fun t => code (f t))) :
    Copies x (fun t => code (a,f t)) := by
  simp_rw [HodgeLift.code_prod]
  exact (const x _).pair h

theorem suffix (a : A) (f : X → B) :
    Copies (fun t => code (a,f t)) (fun t => code (f t)) := by
  simp_rw [HodgeLift.code_prod]
  exact snd (fun _ => code a) (fun t => code (f t))

end FourierSchur.InteractionLayerEvolve.Copies

end
end

-- Interaction Layer Evolve Prior
section

/-! Which rectangles have been executed at a prefix of a physical cut
schedule? This set depends on the coherent scan key. -/
set_option autoImplicit false
set_option maxHeartbeats 910000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryKey QueryCutLevel QuerySegmentsStatic
open InteractionLayerRoute (Slot table slotOf)
open QueryScan (Input len)
open QueryCapacityPack (Sector)
variable {M d : ℕ} {S : Type} [DecidableEq S] [Fintype S]
  (e : Fin (2*M) ≃ S) (rs : Layer S d) (m : ℕ)
  (z : Input (2*M) (keyBits (2*M) d))

def assigned (g : Slot) (a : Fin rs.length) :=
  g.j = (item rs a).I.card ∧
    ∃ i, InteractionLayerRoute.owner z g i ∧ (z i).1 = key e m (rs.get a)

def prior (L : List Slot) :=
  univ.filter fun a => ∃ g ∈ L, assigned e rs m z g a

variable {e rs m z} {o : S → Bool} {g q : Slot} {a b : Fin rs.length}

omit [Fintype S] in
theorem assigned_slot (hz : ∀ i, len z i ≤ M)
    (hg : assigned e rs m z g a) (hq : assigned e rs m z q a) : g = q := by
  obtain ⟨hj,i,hi,hi'⟩ := hg
  obtain ⟨hj',k,hk,hk'⟩ := hq
  have he := hi.2.symm.trans
    (((InteractionLayerRoute.address_iff hz i k).mpr (hi'.trans hk'.symm)).trans hk.2)
  rcases g with ⟨K,j,r⟩
  rcases q with ⟨K',j',r'⟩
  change (K,r) = (K',r') at he
  have hc : j = j' := hj.trans hj'.symm
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  rw [hc]

omit [Fintype S] in
theorem assigned_index (hz : ∀ i, len z i ≤ M) (hl : Level m rs)
    (hs : Static rs) (hr : Regular o rs)
    (ha : assigned e rs m z g a) (hb : assigned e rs m z g b) : a = b := by
  obtain ⟨_,i,hi,hi'⟩ := ha
  obtain ⟨_,k,hk,hk'⟩ := hb
  have he := InteractionLayerRoute.unique_owner hz hi hk
  subst k
  have hc : item rs a = item rs b := congrArg Prod.fst
    (key_injective e hl hs (List.get_mem _ _) (List.get_mem _ _) (hi'.symm.trans hk'))
  by_contra hne
  rcases hr.pulse.2 hne with h|h
  · rw [hc] at h
    exact (hr.live b).1.ne_empty (disjoint_self.mp h)
  · rw [hc] at h
    exact (hr.live b).2.ne_empty (disjoint_self.mp h)

omit [Fintype S] in
theorem prior_idle {L : List Slot} (hn : ¬∃ a, assigned e rs m z g a) :
    prior e rs m z (L ++ [g]) = prior e rs m z L := by
  ext a
  simp only [prior,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨q,hq,h⟩
    rcases List.mem_append.mp hq with hq|hq
    · exact ⟨q,hq,h⟩
    · exact (hn ⟨a,List.mem_singleton.mp hq ▸ h⟩).elim
  · rintro ⟨q,hq,h⟩
    exact ⟨q,List.mem_append_left _ hq,h⟩

theorem run_first {ι : Type} [DecidableEq ι] {p : ι → QueryCapacity.Rect S (Fin d)}
    (o : S → Bool) (h : QueryCapacity.Pulse p) (D t : ℝ) {U : Finset ι} {i : ι} (hi : i ∉ U) :
    run o p D t (insert i U) = QueryPrecision.evolution (H o p i) D t * run o p D t U := by
  rw [run,Finset.sum_insert hi,QueryPrecision.evolution]
  exact TwistSites.rot_sum (Commute.sum_right _ _ _ fun l hl =>
    separate o h (i:=i) (l:=l) (fun e => hi (e.symm ▸ hl))) _

theorem prior_step (hz : ∀ i, len z i ≤ M) (hl : Level m rs)
    (hs : Static rs) (hr : Regular o rs) {L : List Slot} (hn : g ∉ L)
    (ha : assigned e rs m z g a) (D t : ℝ) (v : Sector S d) :
    run o (item rs) D t (prior e rs m z (L ++ [g])) v =
      QueryPrecision.evolution (H o (item rs) a) D t (run o (item rs) D t (prior e rs m z L) v) := by
  have h : prior e rs m z (L ++ [g]) = insert a (prior e rs m z L) := by
    ext b
    simp only [prior,mem_filter,mem_univ,true_and,mem_insert]
    constructor
    · rintro ⟨q,hq,h⟩
      rcases List.mem_append.mp hq with hq|hq
      · exact .inr ⟨q,hq,h⟩
      · exact .inl (assigned_index hz hl hs hr (List.mem_singleton.mp hq ▸ h) ha)
    · rintro (rfl|⟨q,hq,h⟩)
      · exact ⟨g,List.mem_append_right _ (by simp),ha⟩
      · exact ⟨q,List.mem_append_left _ hq,h⟩
  have he : a ∉ prior e rs m z L := by
    intro h
    obtain ⟨q,hq,h'⟩ := (mem_filter.mp h).2
    exact hn (assigned_slot hz h' ha ▸ hq)
  rw [h,run_first _ hr.pulse _ _ he]
  rfl

theorem prior_all (hz : ∀ i, len z i ≤ M) (hl : Level m rs) (hs : Static rs) (hr : Regular o rs)
    {sizes : Finset ℕ} (hj : ∀ r ∈ rs, r.1.I.card ∈ sizes) (x : S → Fin d)
    (hx : encode e rs m (x ∘ e) = z) (D t : ℝ) (v : Sector S d) :
    run o (item rs) D t (prior e rs m z (table M sizes)) v x =
      run o (item rs) D t univ v x := by
  symm
  apply omit_vacant o hr.pulse
  intro a ha s hs' hI
  let l := e.symm s
  have he : Hit e (x ∘ e) l (rs.get a) := by
    change e (e.symm s) ∈ (item rs a).sites ∧ x (e (e.symm s)) ∈ (item rs a).I
    rw [e.apply_symm_apply]
    exact ⟨mem_union_left _ hs',hI⟩
  have hk := encode_live e _ l hl hs (List.get_mem _ _) he
  rw [hx] at hk
  let α := fun _ : Fin (2*M) => (item rs a).I.card
  have hg := (InteractionLayerRoute.get_owner hz α l).1
  exact ha (mem_filter.mpr ⟨mem_univ _,slotOf z α l,
    InteractionLayerRoute.belongs (α:=α) hz (fun _ => hj _ (List.get_mem rs a)) l,rfl,
    QueryScan.pair z l,hg,(QueryScan.pair_mem z l).trans hk⟩)

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Route Bank
section

/-! Extract both controls of a physical slot from the capacity-sort output.
Vacant slots contain a normalized zero-letter word, never a zero vector. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open QueryScan (Input len)
open QueryCapacityPack QueryCapacity QueryPhysical InteractionLayerLayout
open Model
open NandCompiler (zeros)
variable {M w d t n r b p D : ℕ} {g : Slot} {i : Fin (2*M)}

def vacant (g : Slot) : g.Data :=
  ⟨false,zeros g.K,zeros g.K,
    if h : 0 < g.j then EuclideanSpace.single (firstWord g.K h) 1 else 0⟩

theorem vacant_good (D : ℕ) (g : Slot) : (vacant g).good D := by
  simp only [Packet.good,Packet.ctrl,vacant,left,right,zeros,Bool.false_eq_true,
    Finset.filter_false,Finset.image_empty]
  exact ⟨fits_empty _ _,fits_empty _ _⟩

theorem vacant_still (p D : ℕ) (s : Bool → ℝ) (g : Slot) :
    (vacant g).after p D s = (vacant g).before p s := by
  simp [Packet.before,Packet.after,act,QueryPrecision.evolution,ModeDecomposition.rotation,
    QueryPrecision.interaction,Packet.ctrl,vacant,left,right,zeros,Collective.swapSum,
    QueryPrecision.direct,MixedConnection.block]

def occupied (z : Input (2*M) w) (i : Fin (2*M)) (g : Slot) (neg : Bool) (v : Words g.K g.j) :
    g.Data := ⟨neg,mask z i g.K false,mask z i g.K true,v⟩

variable {key : Seq (2*M) d → Input (2*M) w} {u : Seq (2*M) d}
  {α : Fin (2*M) → ℕ} {neg : Fin (2*M) → Bool}

def loadSlot (key : Seq (2*M) d → Input (2*M) w) (τ : Bits t) (u : Seq (2*M) d)
    (α : Fin (2*M) → ℕ) (neg : Fin (2*M) → Bool) (g : Slot)
    (v : Fin (2*M) → Words g.K g.j) : g.Data :=
  if h : ∃ i, owner (key u) g i ∧ α i = g.j then
    ⟨neg h.choose,fun p => (readCell key τ u g p).1.1,fun p => (readCell key τ u g p).2.1,
      v h.choose⟩
  else vacant g

theorem load_eq (τ : Bits t) (hz : ∀ x, len (key u) x ≤ M) (hi : owner (key u) g i)
    (ha : α i = g.j) (v : Fin (2*M) → Words g.K g.j) :
    loadSlot key τ u α neg g v = occupied (key u) i g (neg i) (v i) := by
  have h : ∃ k, owner (key u) g k ∧ α k = g.j := ⟨i,hi,ha⟩
  rw [loadSlot,dif_pos h,unique_owner hz h.choose_spec.1 hi]
  simp only [occupied,read_owner τ hz hi]

theorem load_good (τ : Bits t) (hz : ∀ x, len (key u) x ≤ M)
    {v : Fin (2*M) → Words g.K g.j}
    (hv : ∀ i, owner (key u) g i → α i = g.j → (occupied (key u) i g (neg i) (v i)).good D) :
    (loadSlot key τ u α neg g v).good D := by
  by_cases h : ∃ k, owner (key u) g k ∧ α k = g.j
  · obtain ⟨i,hi,ha⟩ := h
    rw [load_eq τ hz hi ha]
    exact hv i hi ha
  rw [loadSlot,dif_neg h]
  exact vacant_good _ _

variable {X I : Type} [Fintype I]

def loadBank (key : Seq (2*M) d → Input (2*M) w) (τ : I → Bits t) (u : I → Seq (2*M) d)
    (α : I → Fin (2*M) → ℕ) (neg : I → Fin (2*M) → Bool)
    (v : ∀ g : Slot, I → Fin (2*M) → Words g.K g.j) : BankData I :=
  fun g l => loadSlot key (τ l) (u l) (α l) (neg l) g (v g l)

theorem packed_layout {sizes : Finset ℕ} (p b : ℕ) (s : Bool → ℝ) (hs : ∀ c, |s c| ≤ 1)
    (hc : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ r)
    (key : Seq (2*M) d → Input (2*M) w) (τ : I → Bits t) (u : I → Seq (2*M) d)
    (α : I → Fin (2*M) → ℕ) (neg : I → Fin (2*M) → Bool)
    (v : ∀ g : Slot, I → Fin (2*M) → Words g.K g.j) (z : I → Space n)
    (hz : ∀ l x, len (key (u l)) x ≤ M)
    (hv : ∀ g ∈ table M sizes, ∀ l i, owner (key (u l)) g i → α l i = g.j →
      (occupied (key (u l)) i g (neg l i) (v g l i)).good D) (a : X → I → ℂ) :
    QuerySegmentsBank.Layout p M r D b (0+BitCircuit.width (QueryPhysical.Raw (2*M) b))
      (fun x => ∑ l, a x l • start p s (loadBank key τ u α neg v) z (table M sizes) l)
      (fun x => ∑ l, a x l • finish p D s (loadBank key τ u α neg v) z (table M sizes) l) :=
  bank_layout p b s hs hc hj _ z (fun g hg l => load_good (τ l) (hz l) (hv g hg l)) a

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Full
section

/-! A full-alphabet row in physical order. Replacing one padded subword
changes precisely its own slot and leaves all other wires fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1060000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open Model Control QueryPhysical
open NandCompiler (ket zeros)
open QueryScan (Input len)
open QueryCapacityPack (Sector)
open InteractionLayerEvolve (word full control fixed_word occupied_word)
open ElementaryFixed (quant)
open BitCircuit (code)
variable {S : Type} {n M w d K p j : ℕ} {i : Fin (2*M)} {z : Input (2*M) w}

def timeCtrl (p : ℕ) (s : Bool → ℝ) (z : Input (2*M) w) (i : Fin (2*M)) (K : ℕ)
    (neg : Fin (2*M) → Bool) := control z i K (quant p (s (neg i))) (neg i)

def fullBits (p : ℕ) (s : Bool → ℝ) (z : Input (2*M) w) (e : Fin (2*M) ≃ S)
    (blank : Fin d) (neg : Fin (2*M) → Bool) (x : S → Fin d) : SlotBits p :=
  fun g => if h : ∃ i, owner z g i then
    if hd : d = g.j then
      let bits : Bits (wiresCount p g.K d) :=
        code (timeCtrl p s z h.choose g.K neg,word z h.choose e g.K blank x)
      fun l => bits (Fin.cast (congrArg (wiresCount p g.K) hd.symm) l)
    else zeros _
  else zeros _

variable (p : ℕ) (s : Bool → ℝ) (e : Fin (2*M) ≃ S) (blank : Fin d)
    (neg : Fin (2*M) → Bool) (x : S → Fin d)

theorem fullBits_hit (hz : ∀ m, len z m ≤ M) (hi : owner z ⟨K,d,j⟩ i) :
    fullBits p s z e blank neg x ⟨K,d,j⟩ =
      code (timeCtrl p s z i K neg,word z i e K blank x) := by
  have h : ∃ k, owner z ⟨K,d,j⟩ k := ⟨i,hi⟩
  rw [fullBits,dif_pos h,dif_pos rfl,unique_owner hz h.choose_spec hi]
  rfl

theorem fullBits_same (hz : ∀ m, len z m ≤ M) (hi : owner z ⟨K,d,j⟩ i)
    (u : Tableaux.Word (K+K) d) (g : Slot) (hne : g ≠ ⟨K,d,j⟩) :
    fullBits p s z e blank neg ((full z i e K blank x).restore u) g =
      fullBits p s z e blank neg x g := by
  by_cases h : ∃ k, owner z g k
  · by_cases hd : d = g.j
    · have hk : (z h.choose).1 ≠ (z i).1 := by
        intro he
        have ha : (g.K,g.index) = (K,j) :=
          h.choose_spec.2.symm.trans (((address_iff hz _ _).mpr he).trans hi.2)
        rcases g with ⟨K',d',j'⟩
        simp only [Prod.mk.injEq] at ha
        exact hne (by rw [ha.1,ha.2,hd])
      rw [fullBits,fullBits,dif_pos h,dif_pos h,dif_pos hd,dif_pos hd,
        fixed_word z i e K blank x hk g.K u]
    · simp only [fullBits,dif_pos h,dif_neg hd]
  · simp only [fullBits,dif_neg h]

theorem fullBits_replace (hz : ∀ m, len z m ≤ M) (hi : owner z ⟨K,d,j⟩ i)
    (u : Tableaux.Word (K+K) d) (hu : (full z i e K blank x).Padded u) :
    fullBits p s z e blank neg ((full z i e K blank x).restore u) ⟨K,d,j⟩ =
      code (timeCtrl p s z i K neg,u) := by
  rw [fullBits_hit _ _ _ _ _ _ hz hi,occupied_word z i e K blank x u hu]

variable [Fintype S] [DecidableEq S]

def fullFrame (p : ℕ) (s : Bool → ℝ) (z : Input (2*M) w) (e : Fin (2*M) ≃ S)
    (blank : Fin d) (neg : Fin (2*M) → Bool) (tag : Bits n) (v : Sector S d) :=
  ∑ x, v x • ket (rows p (fullBits p s z e blank neg x) tag (table M {d}))

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Idle
section

/-! Idle singleton rows contain a single real site and no second arm. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open Finset QueryPhysical InteractionLayerEvolve
open QueryScan (Input freq)
open InteractionLayerLayout (act fits_empty)
variable {M w d K p D : ℕ} {i : Fin (2*M)} {z : Input (2*M) w}

theorem freq_idle {S : Type} [DecidableEq S] {e : Fin (2*M) ≃ S} {x : S → Fin d}
    (ha : Arms z i e x {e i} ∅ univ) :
    freq z i false ≤ 1 ∧ freq z i true = 0 := by
  constructor
  · rw [QueryScan.freq,Finset.card_le_one]
    intro a ha' b hb'
    exact e.injective ((mem_singleton.mp ((ha.1 a).mp (mem_filter.mp ha').2).1).trans
      (mem_singleton.mp ((ha.1 b).mp (mem_filter.mp hb').2).1).symm)
  · rw [QueryScan.freq,Finset.card_eq_zero]
    exact Finset.eq_empty_of_forall_notMem fun a h =>
      notMem_empty _ (((ha.2 a).mp (mem_filter.mp h).2).1)

theorem idle_bound (h : freq z i false ≤ 1) (t : ElementaryFixed.W p) :
    (left (control z i K t false)).card ≤ 1 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_le_one]
  intro a ha b hb
  have h₁ : a.val < freq z i false := of_decide_eq_true (mem_filter.mp ha).2
  have h₂ : b.val < freq z i false := of_decide_eq_true (mem_filter.mp hb).2
  exact Fin.ext (by omega)

theorem idle_right (h : freq z i true = 0) (t : ElementaryFixed.W p) :
    right (control z i K t false) = ∅ := by
  simp [right,InteractionLayerEvolve.control,mask,h]

theorem idle_good (hD : 0 < D) (h : freq z i false ≤ 1 ∧ freq z i true = 0) (v : Words K d) :
    Packet.good D ⟨false,mask z i K false,mask z i K true,v⟩ := by
  let t := ElementaryFixed.quant 0 0
  change fits D (left (control z i K t false)) v ∧ fits D (right (control z i K t false)) v
  rw [idle_right h.2]
  refine ⟨?_,fits_empty _ _⟩
  intro _ l hl
  have ht := RefinementPad.width_le l.1
  exact (Nat.not_le_of_lt hl (ht.trans ((idle_bound h.1 t).trans hD))).elim

theorem idle_act (h : freq z i true = 0) (t : ElementaryFixed.W p) (s : ℝ) (v : Words K d) :
    act D (control z i K t false) s v = v := by
  rw [act,idle_right h]
  simp [QueryPrecision.evolution,ModeDecomposition.rotation,QueryPrecision.interaction,InteractionLayerEvolve.control,
    Collective.swapSum,QueryPrecision.direct,MixedConnection.block]

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Rank
section

/-! The dyadic rank of every representative is computed by a second
segmented scan on one eligibility bit. The lookup key includes that bit,
so a non-representative can never answer a live slot query. -/
set_option autoImplicit false
set_option maxHeartbeats 970000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open QueryCapacity QueryCapacityPack Capacity
open QueryScan (Input marks pair)
open RoutingCircuit BitCircuit
variable {M w K : ℕ} {z : Input (2*M) w} {g : Slot} {i : Fin (2*M)}

def classKey (z : Input (2*M) w) (K : ℕ) : Input (2*M) 0 :=
  fun i => (0,eligible (shell z) (stride K) i)

def ticket (z : Input (2*M) w) (K : ℕ) (i : Fin (2*M)) :=
  ((classKey z K i).2,pos (marks (classKey z K)) i)

theorem slot_class (hz : ∀ k, QueryScan.len z k ≤ M) (hk : K ∈ buckets M) :
    (classKey z K i).2 = true ↔ pair z i = i ∧ box z i = K := by
  change eligible (shell z) (stride K) i = true ↔ _
  rw [active_iff _ (bound_shell hz) hk,bucket,Finset.mem_filter]
  change (_ ∧ 0 < extent (marks z) i ∧ cap M (extent (marks z) i) = K) ↔ _
  rw [extent,row_val,len_val]
  by_cases hp : pair z i = i
  · rw [if_pos (congrArg Fin.val hp)]
    exact ⟨fun h => ⟨hp,h.2.2⟩,fun h =>
      ⟨Finset.mem_univ _,Nat.zero_lt_of_lt (pos_lt z i),h.2⟩⟩
  rw [if_neg (fun h => hp (Fin.ext h))]
  simp [hp]

theorem ticket_pos (h : (classKey z K i).2 = true) :
    (ticket z K i).2.val = CapacityOrder.rank (shell z) (stride K) i := by
  change (pos (marks (classKey z K)) i).val = _
  rw [pos_val,QueryScan.pos,Finset.card_filter,CapacityOrder.rank]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h]
  simp [classKey,and_comm]

theorem ticket_owner (hz : ∀ k, QueryScan.len z k ≤ M) (hk : g.K ∈ buckets M)
    (hg : g.index < 4*M/g.K) :
    ticket z g.K i = (true,idx (2*M) g.index) ↔ owner z g i := by
  have hb : g.index ≤ 2*(2*M) :=
    (hg.le.trans (Nat.div_le_self _ _)).trans (by omega)
  constructor
  · intro he
    have h : (classKey z g.K i).2 = true := congrArg Prod.fst he
    obtain ⟨hp,hb'⟩ := (slot_class hz hk).mp h
    refine ⟨hp,?_⟩
    rw [address,hb',placeAt,hp,← ticket_pos h,he]
    exact congrArg (Prod.mk g.K) (idx_val _ hb)
  · intro he
    have hb' : box z i = g.K := congrArg Prod.fst he.2
    have h := (slot_class hz hk).mpr ⟨he.1,hb'⟩
    refine Prod.ext h (Fin.ext ?_)
    change (ticket z g.K i).2.val = (idx (2*M) g.index).val
    rw [ticket_pos h,idx_val _ hb,← (owner_size hz he).2.2,placeAt,he.1]

theorem bit_formula (z : Input (2*M) w) (K : ℕ) (i : Fin (2*M)) :
    (!decide ((row (marks z) i).val < i.val) &&
      Primitives.inBin (stride K) (len (marks z) i).val) = (classKey z K i).2 := by
  have h := QueryScan.pair_le z i
  change _ = Primitives.inBin (stride K) (extent (marks z) i)
  rw [extent,row_val]
  by_cases he : (pair z i).val = i.val
  · rw [if_pos he,he]
    simp
  · have ht : (pair z i).val < i.val := lt_of_le_of_ne h he
    simp [he,ht,Primitives.inBin]

def rankFee (n w : ℕ) :=
  n * QueryScan.rate n w + n * (12*CapacityCircuit.bits n+25) + n * QueryScan.rate n 0

theorem class_from (M w K : ℕ) :
    From (@marks (2*M) w) (fun z => classKey z K) ((2*M)*(12*CapacityCircuit.bits (2*M)+25)) := by
  apply From.tab
  intro i
  let h := (From.self (@marks (2*M) w)).get i
  have ht := PrefixCircuit.gate (fun a b => !a && b)
    (h.fst.map (CapacityCircuit.lt_fixed _ i.val))
    (h.snd.snd.snd.fst.map (CapacityCircuit.bin_cost _ (stride K)))
  have hc := (LabelRankBits.const (@marks (2*M) w) (0 : RoutingRecord.Word 0)).pair ht
  refine SparseLookup.from_eq (hc.weaken (by omega)) ?_
  exact fun z => Prod.ext rfl (bit_formula z K i)

theorem append_copy {X A B : Type} [Encoding A] [Encoding B]
    {a : X → A} {b : X → B} {s : ℕ} (h : From a b s) :
    From a (fun x => (a x,b x)) s := by
  have hc := (From.self a).pair h
  rw [Nat.zero_add] at hc
  exact hc

theorem wire_after {X A B C : Type} [Encoding A] [Encoding B] [Encoding C]
    {a : X → A} {b : X → B} {c : X → C} {s : ℕ} (h : From a b s) (hw : From b c 0) :
    From a c s := h.trans hw

theorem ticket_wires (M K w : ℕ) :
    From (fun z : Input (2*M) w => (classKey z K,marks (classKey z K)))
      (fun z => ticket z K) 0 := by
  let h := From.self (fun z : Input (2*M) w => (classKey z K,marks (classKey z K)))
  apply From.wires
  intro i
  exact ((h.fst.get i).snd).pair ((h.snd.get i).snd.snd.fst)

theorem ticket_from (M w K : ℕ) :
    From (fun z : Input (2*M) w => z) (fun z => ticket z K) (rankFee (2*M) w) := by
  let f := fun z : Input (2*M) w => classKey z K
  have ht := (QueryScan.compile (2*M) w).trans (class_from M w K)
  have hs := append_copy ((QueryScan.compile (2*M) 0).restrict f)
  unfold rankFee
  exact ht.trans (wire_after hs (ticket_wires M K w))

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Evolve Fiber
section

/-! A cut splits words into fibers of its complete reversible key. The
alphabet dictionary and physical slot are fixed inside one such fiber. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryKey QueryCutLevel
open QueryCapacityPack (Sector)
open Tableaux (Word)
open QueryScan (Input)
variable {S : Type} [Fintype S] [DecidableEq S] {M K d j m : ℕ}
  {rs : Layer S d} {r : Item S d} {e : Fin (2*M) ≃ S}
  {z : Input (2*M) (keyBits (2*M) d)} {i : Fin (2*M)}
  {α : Fin j ↪ Fin d} (u : Fin j)
  (hl : Level m rs) (hs : Static rs) (hr : r ∈ rs)
  (hi : (z i).1 = key e m r) (hα : univ.map α = r.1.I)

def fiber (e : Fin (2*M) ≃ S) (rs : Layer S d) (m : ℕ)
    (z : Input (2*M) (keyBits (2*M) d)) (x : S → Fin d) :=
  encode e rs m (x ∘ e) = z

include hl hs hr hi
theorem fiber_hit {x : S → Fin d} (hx : fiber e rs m z x) {l : Fin (2*M)}
    (hl' : (z l).1 = (z i).1) : Hit e (x ∘ e) l r :=
  (encode_iff e _ l hl hs hr).mp ((congrArg Prod.fst (congrFun hx l)).trans (hl'.trans hi))

theorem fiber_arms {x : S → Fin d} (hx : fiber e rs m z x) :
    Arms z i e x r.1.A r.1.B r.1.I := by
  rw [← show encode e rs m (x ∘ e) = z from hx]
  exact cut_arms e x i hl hs hr (fiber_hit hl hs hr hi hx rfl)

include hα
theorem fiber_ready (x : S → Fin d) (hx : fiber e rs m z x) (y : S → Fin d) (K : ℕ) :
    (chart z i e K α y u).Ready x := by
  intro a
  have hy := (fiber_hit hl hs hr hi hx (address_spec z i (K:=K) a).1).2
  rw [← hα] at hy
  obtain ⟨v,_,hv⟩ := mem_map.mp hy
  exact ⟨v,hv⟩

theorem fiber_closed (y : S → Fin d) (K : ℕ) :
    (chart z i e K α y u).Closed (fiber e rs m z) := by
  intro x hx w
  let c := chart z i e K α x u
  change encode e rs m (c.restore w ∘ e) = z
  funext l
  refine Prod.ext ?_ ?_
  · by_cases h : e l ∈ Set.range c.axis
    · obtain ⟨a,ha⟩ := h
      have he : address z i (K:=K) a = l := e.injective ha
      have hzi : (z l).1 = (z i).1 := he ▸ (address_spec z i (K:=K) a).1
      refine (encode_live e _ l hl hs hr
        ⟨(fiber_hit hl hs hr hi hx hzi).1,?_⟩).trans (hzi.trans hi).symm
      change c.restore w (e l) ∈ _
      rw [← ha,c.at_axis,← hα]
      exact mem_map.mpr ⟨_,mem_univ _,rfl⟩
    · have hne : c.restore w (e l) = x (e l) := c.away w h
      refine Eq.trans ?_ (congrArg Prod.fst (congrFun hx l))
      simp only [encode,Function.comp_apply,hne]
      rfl
  · refine Eq.trans ?_ (congrArg Prod.snd (congrFun hx l))
    rfl

variable {E : Type} [AddCommMonoid E] [Module ℂ E]

theorem fiber_expand (y : S → Fin d) (K : ℕ) (v : Sector S d) (f : (S → Fin d) → E) :
    (∑ x : {x // fiber e rs m z x}, v x.val • f x.val) =
      ∑ a : (chart z i e K α y u).Kept (fiber e rs m z), ∑ w : Word (K+K) j,
        (chart z i e K α a.val u).slice v w • f ((chart z i e K α a.val u).restore w) :=
  (chart z i e K α y u).expand (fiber e rs m z)
    (fun x hx => fiber_ready u hl hs hr hi hα x hx y K)
    (fiber_closed u hl hs hr hi hα y K) v f

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Evolve Idle
section

/-! Idle singleton records keep their letter. Their second physical mask
is empty and the first mask has only its initial position enabled. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryCapacity
open PrefixCoordinates (Sites)
open QueryCapacityPack (Sector)
open QueryPhysical (left right fits)
variable {M n d K p : ℕ} {P Q : Fin n → Finset (Sites M)}
    {e : Fin (2*M) ≃ Sites M} {i : Fin (2*M)}

theorem idle_arms (hn : ¬ ∃ l, e i ∈ P l ∪ Q l) (x : Sites M → Fin d) :
    Arms (rotationKey e P Q) i e x {e i} ∅ univ := by
  have hi : (rotationKey e P Q i).2 = false := by
    change decide (∃ l, e i ∈ Q l) = false
    exact decide_eq_false fun ⟨l,h⟩ => hn ⟨l,mem_union_right _ h⟩
  have hk (m : Fin (2*M)) :
      (rotationKey e P Q m).1 = (rotationKey e P Q i).1 ↔ m = i := by
    rw [owner_id,owner,owner,dif_neg hn]
    split
    · rename_i h
      exact iff_of_false (by simp) (fun he => hn (he ▸ h))
    · simp
  constructor <;> intro m <;> rw [hk]
  · simp only [mem_singleton,e.injective.eq_iff,mem_univ,and_true]
    exact ⟨And.left,by rintro rfl; exact ⟨rfl,hi⟩⟩
  · simp only [notMem_empty,false_and,iff_false]
    rintro ⟨he,h⟩
    rw [he,hi] at h
    contradiction

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Evolve Rotation
section

/-! Each occupied group of a rotation acts on the stable subword read
from that group. The order of other disjoint groups is immaterial. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryCapacity
open PrefixCoordinates (Sites)
open QueryCapacityPack (Sector)
variable {M n d K p : ℕ} {P Q : Fin n → Finset (Sites M)}
    {b : Bool} {e : Fin (2*M) ≃ Sites M}

theorem rotation_pulse (h : Pulse (rects P Q d)) (he : ∀ l, P l ∪ Q l ⊆ zone M b)
    {i : Fin (2*M)} {l : Fin n} (hi : e i ∈ P l ∪ Q l)
    (hK : QueryScan.len (rotationKey e P Q) i ≤ K) (blank : Fin d)
    (x : Sites M → Fin d) (t : ElementaryFixed.W p) (D : ℕ) (s : ℝ)
    (v : Sector (Sites M) d) :
    let z := rotationKey e P Q
    let c := full z i e K blank x
    c.slice (QueryPrecision.evolution (H Prod.fst (rects P Q d) l) D s v) =
      InteractionLayerLayout.act D (control z i K t false) s (c.slice v) := by
  have ha := rotation_arms e (separated h blank) h.1 hi x
  have hm : univ.map (Function.Embedding.refl (Fin d)) = univ := by simp
  have ht := ha.pulse hm hK (h.1 l) blank t (o:=Prod.fst)
    (color he l).1 (color he l).2 D s v
  simpa only [Bool.xor_self,Bool.false_eq_true,if_false] using! ht

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Evolve Steps
section

/-! Assigning actual scan rows to the listed occurrences of the physical
slot requests. Labels of unused sites select the identity operator. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryCapacity
open PrefixCoordinates (Sites)
open QueryCapacityPack (Sector)
open InteractionLayerRoute (Slot slotOf table)
variable {M n d D : ℕ} (e : Fin (2*M) ≃ Sites M)
    (P Q : Fin n → Finset (Sites M)) {b : Bool}

def group (g : Slot) : Option (Fin n) :=
  if h : ∃ i, InteractionLayerRoute.owner (rotationKey e P Q) g i then
    (owner e P Q h.choose).getLeft?
  else none

def rotStep (g : Slot) (D : ℕ) (s : ℝ) (v : Sector (Sites M) d) :=
  match group e P Q g with
  | none => v
  | some l => QueryPrecision.evolution (H Prod.fst (rects P Q d) l) D s v

variable {e P Q} {g : Slot} {i : Fin (2*M)} {l : Fin n}

theorem group_eq (he : ∀ l, P l ∪ Q l ⊆ zone M b)
    (hi : InteractionLayerRoute.owner (rotationKey e P Q) g i) :
    group e P Q g = (owner e P Q i).getLeft? := by
  have h : ∃ j, InteractionLayerRoute.owner (rotationKey e P Q) g j := ⟨i,hi⟩
  rw [group,dif_pos h,InteractionLayerRoute.unique_owner (rotation_bound e he) h.choose_spec hi]

theorem group_hit (h : Separated P Q) (he : ∀ l, P l ∪ Q l ⊆ zone M b)
    (hi : InteractionLayerRoute.owner (rotationKey e P Q) g i) (hl : e i ∈ P l ∪ Q l) :
    group e P Q g = some l := by
  rw [group_eq he hi,(owner_iff e h i l).mpr hl]
  rfl

theorem rotStep_hit (h : Separated P Q) (he : ∀ l, P l ∪ Q l ⊆ zone M b)
    (hi : InteractionLayerRoute.owner (rotationKey e P Q) g i) (hl : e i ∈ P l ∪ Q l)
    (D : ℕ) (s : ℝ) (v : Sector (Sites M) d) :
    rotStep e P Q g D s v = QueryPrecision.evolution (H Prod.fst (rects P Q d) l) D s v := by
  rw [rotStep,group_hit h he hi hl]

theorem rotStep_idle (he : ∀ l, P l ∪ Q l ⊆ zone M b)
    (hi : InteractionLayerRoute.owner (rotationKey e P Q) g i)
    (hl : ¬ ∃ l, e i ∈ P l ∪ Q l) (D : ℕ) (s : ℝ) (v : Sector (Sites M) d) :
    rotStep e P Q g D s v = v := by
  rw [rotStep,group_eq he hi,owner,dif_neg hl]
  rfl

theorem rotStep_empty (hn : ¬ ∃ i, InteractionLayerRoute.owner (rotationKey e P Q) g i)
    (D : ℕ) (s : ℝ) (v : Sector (Sites M) d) : rotStep e P Q g D s v = v := by
  rw [rotStep,group,dif_neg hn]

theorem group_witness (hg : group e P Q g = some l) :
    ∃ i, InteractionLayerRoute.owner (rotationKey e P Q) g i ∧ owner e P Q i = .inl l := by
  unfold group at hg
  split at hg
  · rename_i h
    refine ⟨_,h.choose_spec,?_⟩
    cases hu : owner e P Q h.choose <;> simp [hu] at hg ⊢
    exact hg
  · contradiction

theorem group_unique (he : ∀ l, P l ∪ Q l ⊆ zone M b)
    {r : Slot} (hg : group e P Q g = some l) (hr : group e P Q r = some l)
    (hd : g.j = r.j) : g = r := by
  obtain ⟨i,hi,h₁⟩ := group_witness hg
  obtain ⟨k,hk,h₂⟩ := group_witness hr
  have hm := (InteractionLayerRoute.address_iff (rotation_bound e he) i k).mpr
    ((owner_id e P Q _ _).mpr (h₁.trans h₂.symm))
  have hc := hi.2.symm.trans (hm.trans hk.2)
  rcases g with ⟨g,j,p⟩
  rcases r with ⟨r,l,q⟩
  change (g,p) = (r,q) at hc
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hc
  change j = l at hd
  rw [hd]

theorem group_all (h : Separated P Q) (he : ∀ l, P l ∪ Q l ⊆ zone M b)
    (e : Fin (2*M) ≃ Sites M) (d : ℕ) (l : Fin n) (s : Sites M) (hs : s ∈ P l) :
    ∃ g ∈ table M {d}, group e P Q g = some l := by
  let z := rotationKey e P Q
  let i := e.symm s
  have hz := rotation_bound e he
  have hi : e i ∈ P l ∪ Q l := by
    rw [show e i = s from e.apply_symm_apply s]
    exact mem_union_left _ hs
  let α := fun _ : Fin (2*M) => d
  refine ⟨slotOf z α i, InteractionLayerRoute.belongs hz (fun _ => mem_singleton_self _) i,?_⟩
  obtain ⟨hg,_⟩ := InteractionLayerRoute.get_owner hz α i
  apply group_hit h he hg
  rw [← owner_iff e h, (owner_id e P Q _ _).mp (QueryScan.pair_mem z i)]
  exact (owner_iff e h _ _).mpr hi

def chosen (e : Fin (2*M) ≃ Sites M) (P Q : Fin n → Finset (Sites M)) (L : List Slot) :=
  univ.filter fun l => ∃ g ∈ L, group e P Q g = some l

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Width Cut
section

/-! Every partial product of the split pulse stays in the parent sector. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset InteractionLayerRoute QuerySegmentsTemplate QuerySegmentsParents
open QuerySegmentsStatic QueryFlow TransportBlocks
open QueryKey (Layer Item Hit encode Static)
variable {S : Type} [Fintype S] [DecidableEq S] {M K d w D m : ℕ}
    {rs : Layer S d} {o : S → Bool} {e : Fin (2*M) ≃ S}

theorem cut_stable (hr : Regular o rs) (i : Fin rs.length) (D t : ℝ)
    (u : Sector (sector e rs w)) : ∃ v : Sector (sector e rs w),
    QueryPrecision.evolution (H o (item rs) i) D t (embed e _ u) = embed e _ v := by
  let A := lhs rs
  let B := rhs rs
  let F := parts (d := d) (blocks A B e) (tone A B o)
  have hT := QuerySegmentsParents.unique A B e hr.pulse.1 hr.aligned
  have hp (a : Parent A B) (l r : Fin d) :
      QueryFlow.global e (F a l r) = MixedConnection.block o a.val l r :=
    part_action A B e o (fun j => (hr.solid j).1) (fun j => (hr.solid j).2) a l r
  let I := (item rs i).I
  let G := ∑ l ∈ I, ∑ r ∈ I, F (left A B i) l r * F (right A B i) r l

  have hg : H o (item rs) i = QueryFlow.global e G := by
    simp only [G,map_sum,global_mul,hp]
    rfl
  rw [hg]
  apply keep
  intro v hv
  unfold G
  rw [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun r _ => ?_
  exact preserve (b := tone A B o) hT
    (preserve (b := tone A B o) hT hv (right A B i) r l) (left A B i) l r

theorem run_cut (hr : Regular o rs) (D t : ℝ) (U : Finset (Fin rs.length))
    (u : Sector (sector e rs w)) : ∃ v : Sector (sector e rs w),
    run o (item rs) D t U (embed e _ u) = embed e _ v := by
  induction U using Finset.induction_on with
  | empty =>
    rw [run_empty]
    exact ⟨u,rfl⟩
  | @insert i U hi ih =>
    obtain ⟨v,hv⟩ := ih
    have heq : run o (item rs) D t (insert i U) =
        QueryPrecision.evolution (H o (item rs) i) D t * run o (item rs) D t U := by
      rw [run,Finset.sum_insert hi,QueryPrecision.evolution]
      exact TwistSites.rot_sum (Commute.sum_right _ _ _ fun l hl =>
        separate o hr.pulse (i := i) (l := l) (fun he => hi (he.symm ▸ hl))) _
    rw [heq,mul_apply_eq_comp,hv]
    exact cut_stable hr i D t v

theorem cut_fits (hr : Regular o rs) (hs : Static rs) (hl : QueryCutLevel.Level m rs)
    (x : S → Fin d) (i : Fin (2*M)) (a : Fin rs.length)
    (hi : Hit e (x ∘ e) i (rs.get a))
    (hK : QueryScan.len (encode e rs m (x ∘ e)) i ≤ K) (neg : Bool)
    (hw : w ≤ D) (t : ℝ) (U : Finset (Fin rs.length)) (u : Sector (sector e rs w)) :
    let z := encode e rs m (x ∘ e)
    Packet.good D ⟨neg,mask z i K false,mask z i K true,
      (cutChart e rs m x i K).slice (run o (item rs) D t U (embed e _ u))⟩ := by
  obtain ⟨v,hv⟩ := run_cut hr D t U u
  rw [hv,embed_eq]
  have ha := cut_arms e x i hl hs (List.get_mem rs a) hi
  have hI := (map_offset m (x (e i))).trans ((hl.cells _ (List.get_mem rs a)).2 _ hi.2).symm
  have bound := (mem_family (T := blocks (lhs rs) (rhs rs) e)).mp (coord_mem v)
  exact ha.good hI hK (hs.sep _ (List.get_mem rs a)) (origin m (x (e i))) neg hw
    (bound (left _ _ a)) (bound (right _ _ a))

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Width Turn
section

/-! Live rotation packets at every intermediate subset of a sweep. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryCapacity InteractionLayerRoute
open PrefixCoordinates (Sites)
open QueryFlow (embed coord Sector)
variable {M n d K w D : ℕ} {P Q : Fin n → Finset (Sites M)}
    {b : Bool} {e : Fin (2*M) ≃ Sites M}

theorem run_zone (h : Pulse (rects P Q d)) (he : ∀ l, P l ∪ Q l ⊆ zone M b)
    (D t : ℝ) (U : Finset (Fin n)) (u : Sector (zoneSpace e (zone M b) d w)) :
    ∃ u' : Sector (zoneSpace e (zone M b) d w),
      run Prod.fst (rects P Q d) D t U (embed e _ u) = embed e _ u' := by
  induction U using Finset.induction_on with
  | empty =>
    rw [run_empty]
    exact ⟨u,rfl⟩
  | @insert i U hi ih =>
    obtain ⟨v,hv⟩ := ih
    have ho : ∀ i ∈ zone M b, ∀ j ∈ zone M b, i.1 = j.1 :=
      fun _ ha _ hb => (show _ = b from (mem_filter.mp ha).2).trans (mem_filter.mp hb).2.symm
    have heq : run Prod.fst (rects P Q d) D t (insert i U) =
        QueryPrecision.evolution (H Prod.fst (rects P Q d) i) D t * run Prod.fst (rects P Q d) D t U := by
      rw [run,Finset.sum_insert hi,QueryPrecision.evolution]
      exact TwistSites.rot_sum (Commute.sum_right _ _ _ fun l hl =>
        separate Prod.fst h (i := i) (l := l) (fun he => hi (he.symm ▸ hl))) _
    rw [heq,mul_apply_eq_comp,hv]
    exact preserve_zone e (P := P i) (Q := Q i) (o := Prod.fst) (h.1 i) (he i) ho D t v

theorem turn_fits (h : Pulse (rects P Q d)) (he : ∀ l, P l ∪ Q l ⊆ zone M b)
    {i : Fin (2*M)} {l : Fin n} (hi : e i ∈ P l ∪ Q l)
    (hK : QueryScan.len (rotationKey e P Q) i ≤ K) (blank : Fin d)
    (x : Sites M → Fin d) (hw : w ≤ D) (t : ℝ) (U : Finset (Fin n))
    (u : Sector (zoneSpace e (zone M b) d w)) :
    let z := rotationKey e P Q
    Packet.good D ⟨false,mask z i K false,mask z i K true,
      (chart z i e K (Function.Embedding.refl _) x blank).slice (run Prod.fst (rects P Q d) D t U (embed e _ u))⟩ := by
  obtain ⟨v,hv⟩ := run_zone h he D t U u
  rw [hv,QueryFlow.embed_eq]
  have ha := rotation_arms e (separated h blank) h.1 hi x
  have hm : univ.map (Function.Embedding.refl (Fin d)) = univ := by simp
  have parent := (QueryFlow.coord_mem v).1
  have sub (A : Finset (Sites M)) (hA : A ⊆ zone M b) :
      A.map e.symm.toEmbedding ⊆ (zone M b).map e.symm.toEmbedding := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp ha
    exact mem_map.mpr ⟨j,hA hj,rfl⟩
  exact ha.good hm hK (h.1 l) blank false hw
    (QuerySegmentsWidth.child (sub _ (fun _ hs => he l (mem_union_left _ hs))) parent)
    (QuerySegmentsWidth.child (sub _ (fun _ hs => he l (mem_union_right _ hs))) parent)

end FourierSchur.InteractionLayerEvolve

end
end

-- Small Digits Accuracy
section

/-! A single precision suffices at all recursive levels. Work in absolute
operator norm, including the entire ancilla bank. -/
set_option autoImplicit false
set_option maxHeartbeats 530000
noncomputable section
namespace FourierSchur.SmallDigits
open Model
open SmallGrowth (errorLayer)
open SmallCornersBits (cap)
open SmallLayer (calls)
variable {n j k D : ℕ}

theorem per_stage (h : j+1 ≤ n) (p : ℕ) :
    errorLayer j p p ≤ 256 * n^2 * ((2:ℝ)^p)⁻¹ := by
  have h₁ : (cap j:ℝ) ≤ n := by exact_mod_cast (SmallRows.cap_k j).trans h
  have h₂ : (j:ℝ) ≤ n := by exact_mod_cast (Nat.le_succ j).trans h
  have h₃ : COneError.scale p ≤ ((2:ℝ)^p)⁻¹ := by
    have u : ((2:ℝ)^p)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    exact pow_le_of_le_one (by positivity) u (by decide : (6:ℕ) ≠ 0)
  have h₄ := calls_linear h
  unfold errorLayer SmallGrowth.loss SmallLayer.err
  calc
    _ ≤ 8 * (3*(n:ℝ)) *
        (5 * n * ((2:ℝ)^p)⁻¹ + n * ((2:ℝ)^p)⁻¹) := by
      have : 0 ≤ COneError.scale p := by unfold COneError.scale; positivity
      gcongr
    _ = 144 * (n:ℝ)^2 * ((2:ℝ)^p)⁻¹ := by ring
    _ ≤ _ := by gcongr; norm_num

theorem total_loss (h : k+1 ≤ n) (p : ℕ) :
    loss p p (k+1) ≤ (k:ℝ) * (256*n^2*((2:ℝ)^p)⁻¹) := by
  induction k with
  | zero => simp [loss]
  | succ k ih =>
    rw [loss,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih (by omega)) (per_stage h p)

theorem accuracy (k D : ℕ) :
    loss (precision (k+1) D) (precision (k+1) D) (k+1) ≤ ((2:ℝ)^D)⁻¹ := by
  let n := k+1
  have h : (256:ℝ)*(n:ℝ)^3*2^D ≤ 2^precision n D := by exact_mod_cast precision_bound n D
  have hn : (k:ℝ) ≤ n := by exact_mod_cast Nat.le_succ k
  refine (total_loss (k:=k) (n:=n) le_rfl (precision n D)).trans ?_
  rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity),← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  calc
    _ ≤ n * (256*(n:ℝ)^2) * 2^D := by gcongr
    _ = 256*(n:ℝ)^3*2^D := by ring
    _ ≤ _ := h

theorem implement (k D : ℕ) :
    let p := precision (k+1) D
    Fourier (k+1) (space p p (k+1)) (cost p p (k+1)) (((2:ℝ)^D)⁻¹) := by
  let p := precision (k+1) D
  obtain ⟨hi,ho,c,hc,ec⟩ := induction_circuit k p p
    (fun _ hj => addresses (Nat.succ_le_succ hj) D)
  exact ⟨hi,ho,c,hc,fun x => (ec x).trans
    (mul_le_mul_of_nonneg_right (accuracy k D) (norm_nonneg _))⟩

end FourierSchur.SmallDigits

end
end

-- Small Cost Base
section

/-! A common width and gate scale at all smaller positive lengths.
The new terms involving the precision alone enter the width additively. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
noncomputable section
namespace FourierSchur.SmallCost
open SmallValid (bits blocks)
open SmallRows (scale storeSize opSize)
open LabelConversion (digits)
variable {n L i k : ℕ}

theorem basics (hn : 1 ≤ n) (h : bits n ≤ L) :
    n ≤ memory n L ∧ poly L ≤ memory n L ∧ memory n L ≤ 2*work n L ∧
    poly L ≤ work n L ∧ n ≤ work n L := by
  have h₁ := (covered L).1
  have h₂ := Nat.mul_le_mul_left n (show bits n+1 ≤ poly L by omega)
  have h₃ := Nat.le_mul_of_pos_left (poly L) hn
  have h₄ : n ≤ n*(bits n+1) := Nat.le_mul_of_pos_right n (Nat.succ_pos (bits n))
  unfold memory work
  omega

theorem bits_le (hi : i ≤ n) : bits i ≤ bits n := Nat.clog_mono_right _ hi

theorem block_le (hi : i ≤ n) (h : bits n ≤ L) : blocks i ≤ block L :=
  Nat.pow_le_pow_left (Nat.add_le_add_right ((bits_le hi).trans h) 1) _

theorem store_bound (hn : 1 ≤ n) (hi : i ≤ n) (h : bits n ≤ L) :
    storeSize i ≤ 6*memory n L ∧ storeSize i ≤ n * span L := by
  have h₁ : (4*i+2)*(bits i+1) ≤ 6*n*(bits n+1) :=
    Nat.mul_le_mul (by omega) (Nat.add_le_add_right (bits_le hi) 1)
  have h₂ : 4*blocks i^2*(bits i+1) ≤ 4*block L^2*(L+1) := by
    have hv := block_le hi h
    have hw := (bits_le hi).trans h
    gcongr
  have hu : storeSize i = (4*i+2)*(bits i+1)+4*blocks i^2*(bits i+1) := by
    unfold storeSize scale
    ring
  rw [hu]
  constructor
  · have hx := (covered L).2.2.1
    unfold memory
    unfold span at hx
    linarith only [h₁,h₂,hx,Nat.zero_le L,Nat.zero_le (poly L)]
  · unfold span
    rw [Nat.mul_add n]
    refine Nat.add_le_add (h₁.trans ?_) (h₂.trans (Nat.le_mul_of_pos_left _ hn))
    rw [Nat.mul_comm 6 n,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1))

theorem op_bound (hn : 1 ≤ n) (hi : i ≤ n) (h : bits n ≤ L) :
    opSize i ≤ work n L := by
  rw [opSize,← Nat.mul_assoc,← sq]
  have hu := Nat.mul_le_mul (Nat.pow_le_pow_left (block_le hi h) 2)
    (store_bound hn hi h).2
  rw [Nat.mul_left_comm _ n] at hu
  exact hu.trans (Nat.mul_le_mul_left n (covered L).2.2.2.1)

theorem test_base (hn : 1 ≤ n) (hi : i ≤ n) (h : bits n ≤ L) :
    i+blocks i ≤ 2*memory n L ∧ blocks i ^ 2 * (i+blocks i) ≤ work n L := by
  have hv := (block_le hi h).trans (covered L).2.1
  obtain ⟨h₁,h₂,_⟩ := basics hn h
  refine ⟨by omega,le_trans ?_ (op_bound hn hi h)⟩
  rw [opSize,← Nat.mul_assoc,← sq]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (SmallRows.room_scale i))
  have hh := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (blocks i)
  unfold scale
  omega

end FourierSchur.SmallCost

end
end

-- Small Uniform Logic TM
section

/-! # Binary TM2 descriptions of the NOT, controlled NOT and square-root gates -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

def Printed (U : UnitaryOn n) :=
  ∃ A : Ix → Numerators n, Fast A ∧ ∀ i, Accurate U (A i) i.val

theorem print_perm (σ : Equiv.Perm (Bits n)) : Printed (perm σ) := by
  apply matrix_printer (fun _ => perm σ) (Small.of_fast (fast_id (α:=Ix)))
  intro x y
  have he : entry n (perm σ) x y = basis (σ y) x :=
    congrArg (fun z : Space n => z x) (perm_basis σ y)
  rw [he,basis_at]
  split
  · exact ⟨@printable_exact Ix _ _ Exact.one,@printable_exact Ix _ _ Exact.zero⟩
  · exact ⟨@printable_exact Ix _ _ Exact.zero,@printable_exact Ix _ _ Exact.zero⟩

theorem print_scalar (z : ℂ) (hz : z = 0 ∨ z = 1 ∨ z = α ∨ z = β) :
    Printable (fun _ : Ix => z.re) ∧ Printable (fun _ : Ix => z.im) := by
  have h₀ := @printable_exact Ix _ _ Exact.zero
  have h₁ := @printable_exact Ix _ _ Exact.one
  have hh := @printable_exact Ix _ _ (Exact.one.div Exact.two)
  rcases hz with rfl|rfl|rfl|rfl
  · exact ⟨h₀,h₀⟩
  · exact ⟨h₁,h₀⟩
  · norm_num [α]
    exact @hh
  · norm_num [β]
    exact ⟨hh,hh.neg⟩

theorem root_values (U : UnitaryOn 2) (a b : ℂ)
    (ha : a = α ∨ a = β) (hb : b = α ∨ b = β) (hs : a+b = 1)
    (he : ∀ x : Space 2, U x = a • x + b • perm cx x) :
    Printed U := by
  apply matrix_printer (fun _ => U) (Small.of_fast (fast_id (α:=Ix)))
  intro x y
  apply print_scalar
  have hi : entry 2 U x y = (a • basis y + b • perm cx (basis y) : Space 2) x :=
    congrArg (fun z : Space 2 => z x) (he _)
  rw [hi,perm_basis,PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,basis_at,basis_at]
  split_ifs <;> simp only [smul_eq_mul,mul_one,mul_zero,zero_add,add_zero,hs] <;> tauto

theorem print_rootX : Printed rootX :=
  root_values rootX α β (.inl rfl) (.inr rfl) coeff_add rootX_eq

theorem print_rootXBack : Printed rootXBack :=
  root_values rootXBack β α (.inr rfl) (.inl rfl) ((add_comm _ _).trans coeff_add) rootXBack_eq

variable {w : ℕ → ℕ} {i j k : ∀ q, Fin (w q)}

theorem uniform_single (g : ∀ q, Gate (w q)) (hw : Fast w)
    (s : ℕ × Ix → Tape) (hs : Fast s)
    (h : ∀ q p, Describes p (g q) (s (q,⟨p⟩))) :
    Uniform parameters w (fun q => [g q]) := by
  let C := fun q => [g q]
  have hk := binary_k C
  have hp := (fast_id (α:=Ix × Ix)).snd.apply (u:=SmallEraseTM.input) (parse C)
  have hx := EffectiveLibraryInteger.tuple (f:=fun t : ℕ × ℕ => t.1)
    (g:=fun t => Ix.mk t.2) hk hp
  have hi := (fast_unsigned.comp hw).apply (u:=Prod.fst) hk
  have hu := hs.apply (u:=fun t : ℕ × ℕ => (t.1,Ix.mk t.2)) hx
  apply (uniform_iff parameters C).mpr
  refine ⟨_,hi.append hu,?_⟩
  intro t
  obtain ⟨ts,h₁,h₂⟩ := Stream.single (h t.1 t.2)
  exact ⟨ts,h₁,congrArg (fun y => unsigned (w t.1) ++ y) h₂⟩

theorem uniform_two (U : UnitaryOn 2) (h : Printed U)
    (hw : Fast w) (hi : Fast (fun q => (i q).val)) (hj : Fast (fun q => (j q).val))
    (hij : ∀ q, i q ≠ j q) :
    Uniform parameters w (fun q => [localGate (pair (i q) (j q) (hij q)) (.inr rfl) U]) := by
  obtain ⟨A,hA,he⟩ := h
  have hp := fast_id (α:=ℕ × Ix)
  exact uniform_single _ hw (fun x => recordTwo (i x.1).val (j x.1).val (A x.2))
    (fast_recordTwo (hi.comp hp.fst) (hj.comp hp.fst) (hA.comp hp.snd))
    (fun q p => describe_two _ _ (hij q) U (A ⟨p⟩) (he ⟨p⟩))

theorem describe_not (i : Fin n) (A : Numerators 1) (h : Accurate (perm (flipPerm 0)) A p) :
    Describes p (bitNot i) (recordOne i.val A) := by
  refine ⟨A,h,?_⟩
  have hw : TMParse.wire (bitNot i) 0 = i.val := by
    change (BinaryQFT.localLayout (oneWire i) (.inl 0)).val = i.val
    rw [layout_active]
    rfl
  rw [TMMatrix.record_eq (bitNot i) A,(TMParse.one_heading (bitNot i) rfl).1,hw]
  rfl

theorem uniform_not (hw : Fast w) (hi : Fast (fun q => (i q).val)) :
    Uniform parameters w (fun q => [bitNot (i q)]) := by
  obtain ⟨A,hA,he⟩ := print_perm (flipPerm (0 : Fin 1))
  have hp := fast_id (α:=ℕ × Ix)
  exact uniform_single _ hw (fun x => recordOne (i x.1).val (A x.2))
    (fast_recordOne (hi.comp hp.fst) (hA.comp hp.snd))
    (fun q p => describe_not (i q) (A ⟨p⟩) (he ⟨p⟩))

theorem uniform_triple (hw : Fast w) (hi : Fast (fun q => (i q).val))
    (hj : Fast (fun q => (j q).val)) (hk : Fast (fun q => (k q).val))
    (hij : ∀ q, i q ≠ j q) (hik : ∀ q, i q ≠ k q) (hjk : ∀ q, j q ≠ k q) :
    Uniform parameters w (fun q => triple (i q) (j q) (k q) (hij q) (hik q) (hjk q)) := by
  have h₁ := uniform_two rootX print_rootX hw hj hk hjk
  have h₂ := uniform_two (perm cx) (print_perm cx) hw hi hj hij
  have h₃ := uniform_two rootXBack print_rootXBack hw hj hk hjk
  have h₅ := uniform_two rootX print_rootX hw hi hk hik
  exact TMAdjoint.uniform_append h₁ (TMAdjoint.uniform_append h₂
    (TMAdjoint.uniform_append h₃ (TMAdjoint.uniform_append h₂ h₅)))

end FourierSchur.SmallUniform

end
end

-- Row Recursion Prefix
section

/-! Algorithm 5.2, lines 3 and 4. Lift the actual parameter change under
the sparse path and apply a clean split and a strict length test. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursion
open Model RectShift AppendInsert BitCircuit
open RowCut (Words)
variable {M r d h w Δ : ℕ} {t A C L G δ : ℝ}

theorem shift (hu : 1 ≤ r+d) (hd : 2 ≤ d) (hs : r+d ≤ 2*M) (h : ℕ)
    (hδ : 0 ≤ δ) (hc : AppendPort.Change M (r+d) w hu t G δ) :
    Step (fun ψ : Words (Source M r d h w) => ‖ψ‖) (start hu 1) (start hu t) G δ := by
  unfold AppendPort.Change at hc
  rw [← AppendPort.column_one] at hc
  have q := (hc.reindex (restrict r d h)).left hδ (fun x => code (lowerClock (key (r+d) x)))
  exact Step.of_move (q.superpose (J:=fun _ : Words (Source M r d h w) => Source M r d h w)
    (fun _ x => x) (fun ψ x => ψ x)) (start_norm hd hs (by norm_num))

def splitPrice (M : ℕ) := 2 * AppendRoute.fee M + 5000*M*(Nat.clog 2 (M+1)+1)

theorem prefix_step (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (w : ℕ) :
    let t := parameter L Δ
    let v := CutWidth.cutoff M (r+2*Δ) w
    Step (fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖) (start (by omega) t)
      (ideal (by omega) t v) (splitPrice M) (Real.exp (-A*L)) := by
  have ht := lt_trans zero_lt_one (parameter_gt hL hΔ)
  have e := Step.of_reach (weight:=fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖)
    (split_and_test (r:=r) (d:=2*Δ) (M:=M) (by omega) (by omega) ht h w
      (CutWidth.cutoff M (r+2*Δ) w))
  have q := e.trans (Step.of_norm (tested_error hL hC hA hΔ hu hs))
  rw [add_zero,zero_add] at q
  exact q

end FourierSchur.RowRecursion

end
end

-- Row Recursion Tail
section

/-! Algorithm 5.2, line 7. Physical split words for the enlarged alphabet.
The only shared data are the full length and the two retained masks.
Both residual words carry their own length on capacity-M registers. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionTail
open Model NandCompiler BitCircuit AppendInsert
open RowRecursionSplit (marks)
open RowRecursion (liftWords lift_norm)
open CutLaw (act)
open RowCut (Words)
variable {M r c d h w : ℕ} {t : ℝ}

abbrev TagReg (M : ℕ) := Fin (M+1) × Bus M

def clock (i : Slots M r c) : TagReg M :=
  (i.1,marks M c i.2.1.2.1,marks M c i.2.1.2.2)

def lengthField (i : Slots M r c) : Fin (M+1) :=
  ⟨i.2.1.1.val,lt_of_le_of_lt (Nat.le_of_lt_succ i.2.1.1.isLt) i.1.isLt⟩

def bits (hc : 1 ≤ c) (i : Slots M r c) :=
  NandCompiler.join (code (clock i))
    (NandCompiler.join (RectOne.variableWord hc (lengthField i) i.2.2.1)
      (RectOne.variableWord hc (lengthField i) i.2.2.2))

theorem bits_inj (hc : 2 ≤ c) (hs : r+c ≤ 2*M) :
    Function.Injective (bits (M:=M) (r:=r) (c:=c) (by omega)) := by
  intro i j e
  rw [bits,bits,Fisher.join_eq] at e
  have hclock : clock i = clock j := BitCircuit.Encoding.inj e.1
  let k : Key M := ⟨0,fun _ _ => 0⟩
  have hu : (⟨k,i⟩ : RowRecursion.Upper M r c) = ⟨k,j⟩ :=
    RowRecursion.unpack_inj hs (Prod.ext (Prod.ext rfl hclock)
      (RowRecursion.wire_inj hc e.2))
  exact eq_of_heq (Sigma.mk.inj hu).2

def state (hc : 1 ≤ d+h) (t : ℝ) (ψ : Words (Source M r d h w)) :=
  liftWords (bits hc) (act (encoder M r (d+h) t) (CutLaw.full M w r d h t ψ))

def target (hs : 1 ≤ r+(d+h)) (ψ : Words (Source M r d h w)) :=
  ∑ x, ψ x • RectEncoder.output hs (AppendPort.label x)

theorem full_norm (ht : 0 < t) (ψ : Words (Source M r d h w)) :
    ‖CutLaw.full M w r d h t ψ‖ = ‖ψ‖ := by
  let B := CutLaw.boundedInput M w (r:=r) (d:=d+h)
    (fun k => HeckeFactor.U (AlphabetMask.low r (d+h)) k t)
  have he : CutLaw.full M w r d h t ψ = act B ψ := by
    apply PiLp.ext
    intro i
    rfl
  rw [he]
  refine iso_norm B ?_ ψ
  unfold B CutLaw.boundedInput
  refine block_iso _ ?_
  intro k
  refine restrict_iso _ ?_ _ Subtype.val_injective
  rw [(HeckeFactor.U_spec (AlphabetMask.low r (d+h)) k.val ht).2]

theorem state_norm (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (ht : 0 < t)
    (ψ : Words (Source M r d h w)) :
    ‖state (by omega) t ψ‖ = ‖ψ‖ := by
  rw [state,lift_norm _ (bits_inj hc hs),iso_norm _ (encoder_iso ht ..),full_norm ht]

end FourierSchur.RowRecursionTail

end
end

-- Recursion Node Extend
section

/-! Algorithm 5.1. Carry the lower pair of paths as spectators through
the upper recursive call. Restore its capacity before the extension. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNodeRows
open Model NandCompiler RectShift
open AppendInsert (Source restrict)
open AppendPort (label lower resize)
open RowRecursionChild (Encoder fits cap restore)
variable {m M r d h w : ℕ} {G H δ ε : ℝ}

theorem upper (hu : 1 ≤ r+d) (h : ℕ) (hδ : 0 ≤ δ)
    (he : Encoder M (r+d) w hu G δ) :
    Move (fun x : Source M r d h w => ket (join (lower r d h x)
      (RectEncoder.input (resize (restrict r d h x) (fits _)))))
      (fun x => front (lower r d h x) (RectEncoder.output hu (label (restrict r d h x))))
      (G+RowRecursionBoundary.price M (cap M (r+d) w) (r+d)) δ := by
  unfold Encoder at he
  have a := he.reindex (fun q : CutWidthProjection.Inputs M (r+d) w => resize q (fits q))
  have p := a.trans (restore M w hu)
  rw [add_zero] at p
  have b := (p.reindex (restrict r d h)).left hδ (lower r d h)
  simp only [front_ket] at b
  exact b

def charge (M u w : ℕ) (G H : ℝ) : ℝ :=
  4*(AppendRoute.fee M : ℝ) + (G + RowRecursionBoundary.price M (cap M u w) u) + H

theorem extend (hu : 2 ≤ r+d) (hs : r+(d+h) ≤ 2*M)
    (hm : M = min m ((r+(d+h))*w)) (hδ : 0 ≤ δ)
    {hu' : 1 ≤ r+d} {hs' : 1 ≤ r+(d+h)}
    (he : Encoder M (r+d) w hu' G δ) (hx : AppendPort.Extension M r d h w hu' hs' H ε) :
    ∀ hy : 1 ≤ r+(d+h), Encoder m (r+(d+h)) w hy (charge M (r+d) w G H) (δ+ε) := by
  intro hy
  have a := exact_move (RecursionNodeSplit.split hu hs w)
  have b := ((a.trans (upper hu' h hδ he)).trans hx)
  rw [zero_add, Nat.cast_mul, Nat.cast_ofNat] at b
  exact RecursionNodeResize.to_encoder hm b

end FourierSchur.RecursionNodeRows

end
end

-- Row Halving End
section

/-! Terminal readout in Algorithm 5.3. V is the direct sum of the physical
permutation encoders of (5.1), without any external flags or masks. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.RowHalving
open Model NandCompiler RectShift
open HalfPhysical (state)
open InitLaunch (Domain)
open CutWidthProjection (Inputs)
open InitCoherent (Length)
open RectRegisters (A)
variable {M r d h v : ℕ} {g δ : ℝ}

def permutation (hd : 2 ≤ r) (x : Domain M r v) : Space (A M r + A M r) :=
  GateBounds.load (HalfRoute.enc M r hd)
    (Matrix.blockDiagonal' (fun i : Length M => HeckePermutation.V i.val r) *ᵥ x.val.val)

theorem target (hd : 2 ≤ r) (x : Domain M r v) :
    state hd le_rfl 1 x = permutation hd x := by
  unfold permutation state InitPromise.coeff InitPromise.restrict HalfOverlap.image
  rw [Matrix.mulVec_mulVec,← Matrix.blockDiagonal'_mul]
  rfl

theorem target_norm (hd : 2 ≤ r) (x : Domain M r v) : ‖permutation hd x‖ = 1 := by
  rw [← target]
  exact state_norm _ _ zero_lt_one _

theorem empty_source (hd : 2 ≤ r+d) (h : ℕ) (x : Domain M (r+d) v) :
    (∑ p : Inputs M (r+d) v, amplitude x p •
      front (AppendPort.lower r d h (AppendPort.weaken r d h p))
        (RectEncoder.output (by omega : 1 ≤ r+d)
          (AppendPort.label (AppendInsert.restrict r d h (AppendPort.weaken r d h p))))) =
    front (zeros (BitCircuit.width (AppendInsert.Bus M))) (permutation hd x) := by
  rw [← target, state_one hd le_rfl x,RectMiddle.front_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [restrict_weaken,empty_lower,RectMiddle.front_smul]
  rfl

theorem extended (_hd : 2 ≤ r+d) (hs : 2 ≤ r+(d+h)) (x : Domain M (r+d) v) :
    (∑ p : Inputs M (r+d) v, amplitude x p •
      RectEncoder.output (by omega : 1 ≤ r+(d+h))
        (AppendPort.label (AppendPort.weaken r d h p))) =
      state hs (by omega) 1 x := by
  rw [state_one]
  rfl

def prefixPrice (M j : ℕ) :=
  A M j + A M j + BitCircuit.width (AppendInsert.Bus M)

/-- Specialize the actual row-extension circuit to empty lower rows, then
reverse that circuit and dispose of the empty physical path registers. -/
theorem readout (hd : 2 ≤ r+d) (hs : 2 ≤ r+(d+h))
    (he : AppendPort.Extension M r d h v (by omega) (by omega) g δ) :
    RoutedBoth (fun x : Domain M (r+d) v => state hs (by omega) 1 x)
      (permutation hd) (g + prefixPrice M (r+d)) δ := by
  let n := A M (r+d) + A M (r+d)
  let t := BitCircuit.width (AppendInsert.Bus M)
  have ext : Routed (fun x : Domain M (r+d) v => front (zeros t) (permutation hd x))
      (fun x => state hs (by omega) 1 x) g δ := by
    obtain ⟨N,hn,hm,c,hc,e⟩ := he.circuit
    refine ⟨N,hn,hm,c,hc,?_⟩
    intro x
    have eq := e (AppendPort.weaken r d h) (amplitude x)
    rw [empty_source hd h x,extended hd hs x] at eq
    have norm : ‖front (zeros t) (permutation hd x)‖ = 1 := by
      rw [front,LinearIsometry.norm_map,target_norm]
    rw [norm,mul_one] at eq
    exact eq
  have pad := ((add_prefix n t).reindex (fun x : Domain M (r+d) v => permutation hd x)).close.routed
  exact ((ext.symm.trans pad.symm).mono (by rfl) (by rw [add_zero])).both

end FourierSchur.RowHalving

end
end

-- Row Halving Loop
section

/-! Algorithm 5.3, lines 5-11. The dyadic schedule shares the original
Fourier label register. Each step returns to t=1 so successive steps may
use different parameters. Every upper and lower change is priced separately. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.RowHalving
open InitSchedule (size)
open InitLaunch (Domain)
open InitDecay (parameter)
open HalfPhysical (state)
variable {M v r d B j b J : ℕ} {A C L g g' : ℝ}

def loss (A L : ℝ) := Real.exp (-A*L)
def stepFee (M b : ℕ) (g g' : ℝ) := g + ((200000*M*(b+1) : ℕ) : ℝ) + g'

theorem one_step (hm : 2 ≤ M) (hj : 2 ≤ j) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ j) (hw : 2*j+M ≤ 2^b)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L))
    (high : AppendPort.Change M (2*j) v (by omega) (parameter B j L) g (loss A L))
    (low : AppendPort.Change M j v (by omega) (parameter B j L) g' (loss A L)) :
    Routed (fun x : Domain M r v => state (by omega : 2 ≤ 2*j) (by omega) 1 x)
      (state hj (by omega) 1) (stepFee M b g g') (loss A L + loss A L + loss A L) := by
  have top := change (by omega : 2 ≤ 2*j) (by omega : r ≤ 2*j) high
  have bot := change hj (by omega : r ≤ j) low
  have mid := HalfPhysical.shrink_step (v:=v) hm hj hb hr hw ha hc hl hM
  exact (top.trans mid.routed).trans bot.symm

theorem base_le (d i : ℕ) : d ≤ size d i := Nat.le_mul_of_pos_left _ (by positivity)

theorem size_next (d i : ℕ) : size d (i+1) = 2 * size d i := by
  rw [size,size,pow_succ']
  ring

def price (M b : ℕ) (G H : ℕ → ℝ) (J : ℕ) :=
  ∑ i ∈ Finset.range J, stepFee M b (G i) (H i)

def Calls (M v B d : ℕ) (A L : ℝ) (G H : ℕ → ℝ) (J : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ i < J,
    AppendPort.Change M (2 * size d i) v (by have := base_le d i; omega)
      (parameter B (size d i) L) (G i) (loss A L) ∧
    AppendPort.Change M (size d i) v (by have := base_le d i; omega)
      (parameter B (size d i) L) (H i) (loss A L)

theorem cast_alphabet {d' n : ℕ} {hd : 2 ≤ d} {hd' : 2 ≤ d'} {hr : r ≤ d} {hr' : r ≤ d'}
    {y : Domain M r v → Model.Space n} {g δ : ℝ} (he : d = d') :
    Routed (state hd' hr' 1) y g δ → Routed (state hd hr 1) y g δ := by
  subst d'
  exact id

theorem halving_loop (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ d) (hw : size d J + M ≤ 2^b)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L))
    (G H : ℕ → ℝ) (calls : Calls M v B d A L G H J hd) :
    Routed (fun x : Domain M r v =>
        state (hd.trans (base_le d J)) (by have := base_le d J; omega) 1 x)
      (state hd (by omega) 1) (price M b G H J)
      (J * (loss A L + loss A L + loss A L)) := by
  induction J with
  | zero =>
    have hi := (Reach.refl (fun x : Domain M r v => state hd (by omega) 1 x)).close.routed
    have he : size d 0 = d := by simp [size]
    refine cast_alphabet (hd':=hd) (hr':=(by omega : r ≤ d)) he ?_
    simpa only [price,Finset.range_zero,Finset.sum_empty,Nat.cast_zero,zero_mul] using hi
  | succ i ih =>
    have he := size_next d i
    have hi := base_le d i
    have hi' : size d i + M ≤ 2^b := by omega
    have next := ih hi' (fun l hl => calls l (by omega))
    obtain ⟨top,bot⟩ := calls i (by omega)
    have this := one_step hm (hd.trans hi) hb (hr.trans hi)
      (by omega : 2 * size d i + M ≤ 2^b) ha hc hl hM top bot
    have result := this.trans next
    rw [price,Finset.sum_range_succ,Nat.cast_succ,add_mul,one_mul]
    rw [add_comm (stepFee _ _ _ _) _,add_comm (loss A L + loss A L + loss A L) _] at result
    refine cast_alphabet (hd':=(by omega : 2 ≤ 2*size d i))
      (hr':=(by omega : r ≤ 2*size d i)) he ?_
    exact result

end FourierSchur.RowHalving

end
end
