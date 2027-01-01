import FourierSchur.CircuitAssembly.CountSortTM
import FourierSchur.Uniformity.PositiveMatchSortCost
import FourierSchur.Uniformity.RefinementAmplify
import FourierSchur.Uniformity.AlphabetSupport
import FourierSchur.Uniformity.CosetBack
import FourierSchur.Uniformity.PositiveVariableMiddleFigureOrder
import FourierSchur.PulseGeneration.PathLabel
import FourierSchur.TensorPowers.SegmentBatch
import FourierSchur.Uniformity.PositiveElementaryArgsPorts
import FourierSchur.Hecke.InitialState
import FourierSchur.Foundations.MatrixMultiplication

-- Main Grover Bundle
section

/-! # Projection of a bounded evaluator with a dyadic flag -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform.MainGrover
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt nat_eq)
open Control (flat)
open NandCompiler (join zeros ket left right join_left join_right separate bits_ext)
open BitCircuit (code width)
open GridFlagAux (branch branch_ket turn pack_turn pack_zero pack_surj)
open scoped Classical
variable {n m a b d k t p q u w N r z : ℕ} {ε δ : ℝ}
variable {f g h l e s j : ℕ → ℕ}

open Control (place pack)
open GridFlagAux (scratch bitvec)
open ElementaryFixed (C cv)
open LinearOccupationDAG (Aux)
open LinearOccupationOracle (precision evaluator accuracy)
open LinearOccupationRetained (tableBits)
open OccupationPreparation (family Fits)
open OccupationSigned (signedFamily)
open MainConstant (mgTableWork mgTable)
open MainCount (mgInit)
open LinearOccupationSampling (count)
variable {κ : ℕ}

open ExactThree (zeroBits)
open GridGroverAssemble (decode code_decode key key_code)
open MainConstant (constants)

theorem projected_of (V : UnitaryOn (n+t)) (c : Circuit n)
    (ψ v : Space n) (lam : ℂ) (f : Bits n → ℂ)
    (hc : run c (ExactThree.ket (zeroBits n)) = ψ)
    (h : ∀ x, split (flat n t) (V (ket (join x (zeros t)))) (zeros t) = f x • ket x)
    (hv : ∀ x, ψ x * f x = lam * v x) :
    split (flat n t)
      (((extend (flat n t) (run c)).trans V) (ExactThree.ket (zeroBits (n+t))))
        (zeroBits t) = lam • v := by
  rw [LinearIsometryEquiv.trans_apply,← GridGroverInput.padded_zero n t,
    show extend (flat n t) (run c) (clean n t (ExactThree.ket (zeroBits n))) =
      clean n t (run c (ExactThree.ket (zeroBits n))) from extend_clean _ _,hc]
  exact GridGroverInput.projected V ψ v lam f h hv

theorem dyadic_value (x : Bits (width (C d))) (z : C d) (hx : x = code z) (hz : ‖cv z‖≤1) :
    run (mgDyad d) (ket (join x (zeros (mgDyadWork d)))) (join x (zeros (mgDyadWork d))) =
      cv z / 2 := by
  subst x
  exact mgDyad_run d z hz

theorem bundled (F : BinaryMap (n+a) (width (C d))) (ha : 0<a)
    (c : Circuit n) (ψ : Space n) (hc : run c (ket (zeroBits n)) = ψ)
    (V : Bits b → Space n) (lam : ℂ) (key : Bits b → Bits a)
    (z : Bits b → Bits n → C d)
    (hz : ∀ i x, output F (join x (key i)) = code (z i x))
    (hu : ∀ i x, ‖cv (z i x)‖≤1)
    (hs : ∀ i x, ψ x * (cv (z i x) / 2) = lam * V i x) :
    let t := a + scratch (width (C d)) (F.count+3) (mgDyadWork d)
    ∃ U : Bits a → UnitaryOn (n+t),
      run (place (flat (n+t) a) (place (flat n t) c) ++
        signal ha (binary F) (mgDyad d)) = multiplex (flat (n+t) a) U ∧
      ∀ i : Bits b, split (flat n t)
        (U (key i) (ket (zeroBits _))) (zeroBits _) = lam • V i := by
  intro t
  obtain ⟨R,hR,hv⟩ := signal_run (n:=n) (a:=a) (m:=width (C d)) (u:=F.count+3)
    (q:=mgDyadWork d) ha (output F) (binary F) (binary_run F) (mgDyad d)
  refine ⟨_,GridGroverInput.prepend (n:=n) (t:=t) (a:=a) _ R c hR,?_⟩
  intro i
  refine projected_of (R (key i)) c ψ (V i) lam (fun x => cv (z i x)/2) hc ?_ (hs i)
  intro x
  have h := hv x (key i)
  have hd := dyadic_value _ _ (hz i x) (hu i x)
  exact h.trans (congrArg (fun v : ℂ => v • ket x) hd)

end FourierSchur.SmallUniform.MainGrover

end
end

-- Main Bundle Count Machine
section

/-! # A generated occupation phase readout -/
set_option autoImplicit false
set_option maxHeartbeats 76000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open TMAdjoint (uniform_append uniform_dagger)
open Control GridFlagAux CountErase CountPhase
open ExactThree (zeroBits ket_norm)
open BinaryQFT (number label transform)
variable {a b κ : ℕ} {f g r s : Circuit n} {δ : ℝ}
variable {B W K : ℕ → ℕ} {F G : ∀ q, Circuit (W q)} {J : ∀ q, Fin (B q)}

open CountReadout (width)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily signedState)
open LinearOccupationOracle (accuracy)

abbrev mdSpare (κ : ℕ) := width κ + (MainReadout.aux (2*κ) + mcPrepScratch κ) + 3

abbrev mdPlane (κ : ℕ) := width κ + (width κ + (MainReadout.aux (2*κ) + mcPrepScratch κ))

def mdTrim {u : ℕ} (a : Circuit (u+0)) : Circuit u := a

def mdSupply (κ : ℕ) : Circuit (mdPlane κ) :=
  mdVacuum (p:=width κ) (y:=mcPrepScratch κ) (MainReadout.aux (2*κ)) (mdTrim (u:=width κ+mcPrepScratch κ) (mcPrep κ 0))

def mdBeam (κ : ℕ) (j : Fin b) : Circuit (mdPlane κ) :=
  mdExecute (p:=width κ) (x:=MainReadout.aux (2*κ)) (mcPrepScratch κ)
    (MainReadout.execute (2*κ) j)

def mdReadout (κ b : ℕ) : Circuit (width κ+mdSpare κ+b) :=
  mdWrap (n:=width κ) (a:=width κ + (MainReadout.aux (2*κ) + mcPrepScratch κ))
    (mdErase (mdSupply κ) (fun j : Fin b => mdBeam κ j))

theorem mdWidth_fast (hk : Small K) : Fast (fun i => width (K i)) :=
  let h := nprod (fast_const 2) hk.binary
  nplus h h

theorem mdAux_fast (hk : Small K) : Fast (fun i => MainReadout.aux (2*K i)) :=
  MainReadout.aux_fast ((Small.const 2).mul hk)

theorem mdSpare_fast (hk : Small K) : Fast (fun i => mdSpare (K i)) :=
  nplus (nplus (mdWidth_fast hk) (nplus (mdAux_fast hk) (mcPrepScratch_fast hk))) (fast_const 3)

theorem mdPlane_fast (hk : Small K) : Fast (fun i => mdPlane (K i)) :=
  nplus (mdWidth_fast hk)
    (nplus (mdWidth_fast hk) (nplus (mdAux_fast hk) (mcPrepScratch_fast hk)))

theorem mdSupply_print (hk : Small K) (hu : ∀ i, 2≤K i) :
    Uniform parameters (fun i => mdPlane (K i)) (fun i => mdSupply (K i)) := by
  have hd := mcPrep_print hk (Small.const 0) hu (fun _ => Nat.zero_le _)
  have trim {w : ℕ → ℕ} {E : ∀ q, Circuit (w q+0)}
      (hp : Uniform parameters (fun q => w q+0) E) :
      Uniform parameters w (fun q => mdTrim (u:=w q) (E q)) := hp
  have h₁ := trim (w:=fun i => width (K i)+mcPrepScratch (K i))
    (E:=fun i => mcPrep (K i) 0) hd
  have he := widen_uniform h₁
    (nplus (mdWidth_fast hk) (nplus (mdAux_fast hk) (mcPrepScratch_fast hk)))
    (fun i => mdCapacity (width (K i)) (MainReadout.aux (2*K i)) (mcPrepScratch (K i)))
  exact carry_uniform he (mdWidth_fast hk)

theorem mdBeam_print (hk : Small K) (hb : Small B) (hj : Fast (fun i => (J i).val))
    (hu : ∀ i, 2≤K i) :
    Uniform parameters (fun i => mdPlane (K i)) (fun i => mdBeam (K i) (J i)) := by
  have he := MainReadout.execute_print ((Small.const 2).mul hk) hb (j:=J) hj
    (fun i => by have := hu i; omega)
  exact widen_uniform he
    (mdPlane_fast hk) (fun i => mdSpace (width (K i)) (MainReadout.aux (2*K i)) (mcPrepScratch (K i)))

theorem mdReadout_print (hk : Small K) (hb : Small B)
    (hu : ∀ i, 2≤K i) (hp : ∀ i, 0<B i) :
    Uniform parameters (fun i => width (K i)+mdSpare (K i)+B i)
      (fun i => mdReadout (K i) (B i)) := by
  have h := mdErase_print (B:=B) (W:=fun i => mdPlane (K i))
    (F:=fun i => mdSupply (K i)) (C:=fun i j => mdBeam (K i) j)
    (mdPlane_fast hk) hb.binary hp (mdSupply_print hk hu)
    (fun {L} hl {I} hi => mdBeam_print (J:=I) (hk.comp hl) (hb.comp hl) hi
      (fun i => hu (L i)))
  exact mdWrap_print (W:=fun i => width (K i))
    (C:=fun i => mdErase (mdSupply (K i)) (fun j : Fin (B i) => mdBeam (K i) j))
    (A:=fun i => width (K i) + (MainReadout.aux (2*K i) + mcPrepScratch (K i))) (B:=B) h

theorem mdBeam_quiet (κ : ℕ) (j : Fin b) : quiet (mdBeam κ j) :=
  quiet_widen (mdSpace (width κ) (MainReadout.aux (2*κ)) (mcPrepScratch κ))
    (MainReadout.execute_quiet (2*κ) j)

end FourierSchur.SmallUniform

end
end

-- Main Shear End Encoder Bound
section

/-! # Wire and gate charges for both directions of the physical mode reorderer -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount.Driver

open Model Control SmallUniform
open LinearOccupationSort (bits)
open Route (ix src dst part body extra circuit)
open ElementarySize (IsPolynomial const index)
variable {m κ b t : ℕ} (D : Driver)

def sortPrice (κ : ℕ) := 25 * (7*(κ+1)) * (κ+1)^2
def copyPrice (κ : ℕ) := 7*(κ+1)+D.fee κ

theorem sortPrice_poly : IsPolynomial sortPrice :=
  ((const 25).mul ((const 7).mul (index.add (const 1)))).mul ((index.add (const 1)).pow 2)

theorem copyPrice_poly : IsPolynomial D.copyPrice :=
  ((const 7).mul (index.add (const 1))).add D.poly

theorem ix_le (hm : 2≤m) (hv : bits m ≤ κ+1) : ix m ≤ κ+1 :=
  (Nat.clog_mono_right 2 (show m+1 ≤ 2*m by omega)).trans hv

theorem sort_price (hm : 2≤m) (hv : bits m ≤ κ+1) (hb : b ≤ κ+1) :
    stableCost m b (planeWidth κ) ≤ m * sortPrice κ := by
  have hi : SmallValid.bits (m+1) ≤ κ+1 := ix_le hm hv
  have he : b+planeWidth κ+SmallValid.bits (m+1)+1 ≤ 7*(κ+1) := by unfold planeWidth; omega
  exact (stableCost_bound hm b (planeWidth κ)).trans
    ((Nat.mul_le_mul_left 25 (Nat.mul_le_mul (Nat.mul_le_mul_left m he)
      (Nat.pow_le_pow_left hi 2))).trans_eq (by unfold sortPrice; ring))

theorem src_price (hv : bits m ≤ κ+1) :
    src m (planeWidth κ) ≤ m*D.copyPrice κ := by
  rw [src,← mul_add]
  exact Nat.mul_le_mul_left m (by unfold planeWidth copyPrice; omega)

theorem dst_price (hm : 2≤m) (hu : 2≤κ) (hv : bits m ≤ κ+1) :
    D.trays m κ ≤ m*D.copyPrice κ := by
  unfold trays dst part body sent
  simp only [← mul_add]
  have ha := (D.bound κ (bits m) hu hv).1
  have hi := ix_le hm hv
  exact Nat.mul_le_mul_left m (by unfold copyPrice; omega)

theorem extra_price (hm : 2≤m) (hv : bits m ≤ κ+1) :
    extra m (planeWidth κ) ≤ m*(2*sortPrice κ + 3) := by
  have h₁ := sort_price hm hv hv
  have h₂ := sort_price hm hv (ix_le hm hv)
  rw [extra,mul_add,mul_left_comm m 2]
  omega

theorem codec_price (hm : 2≤m) (hu : 2≤κ) (hv : bits m ≤ κ+1) :
    (circuit hm (planeWidth κ) (D.sent m κ)).length ≤
      m*(24*sortPrice κ + 3*D.copyPrice κ) := by
  rw [circuit,widen_length]
  apply (codec_fee _ _).trans
  change 12*(stableCost m (bits m) (planeWidth κ) + stableCost m (ix m) (planeWidth κ)) +
    src m (planeWidth κ) + 2*D.trays m κ ≤ _
  have h₁ := sort_price hm hv hv
  have h₂ := sort_price hm hv (ix_le hm hv)
  have h₃ := D.src_price hv
  have h₄ := D.dst_price hm hu hv
  rw [mul_add m,mul_left_comm m 24,mul_left_comm m 3]
  omega

def encodePrice (κ : ℕ) :=
  D.copyPrice κ+(2*sortPrice κ+3)+D.fee κ+
    (2*(24*sortPrice κ+3*D.copyPrice κ)+((κ+2)*8*D.fee κ+2)+(D.fee κ+2))

theorem encodePrice_poly : IsPolynomial D.encodePrice := by
  have hc := D.copyPrice_poly
  have hs := sortPrice_poly
  have ht := ((const 24).mul hs).add ((const 3).mul hc)
  have ha := (((index.add (const 2)).mul (const 8)).mul D.poly).add (const 2)
  exact ((hc.add (((const 2).mul hs).add (const 3))).add D.poly).add
    ((((const 2).mul ht).add ha).add (D.poly.add (const 2)))

theorem encode_length (hm : 2≤m) (hu : 2≤κ) :
    (D.encode hm hu).length =
      2*(circuit hm (planeWidth κ) (D.sent m κ)).length +
        (D.draw (by omega : 0<m) hu).length + (D.dump (by omega : 0<m) hu).length := by
  unfold encode prepared shuffled
  simp only [List.length_append,place_length,dagger_cost]
  ring

theorem encode_bound :
    ∃ P, IsPolynomial P ∧ ∀ m κ (hm : 2≤m) (hu : 2≤κ), bits m ≤ κ+1 →
      D.scratch m κ + (D.encode hm hu).length ≤ m * P κ := by
  refine ⟨D.encodePrice,D.encodePrice_poly,?_⟩
  intro m κ hm hu hv
  have h₁ := D.dst_price hm hu hv
  have h₂ := extra_price hm hv
  have h₃ := Nat.mul_le_mul_left m (D.bound κ (bits m) hu hv).2.1
  have h₄ := D.codec_price hm hu hv
  have h₅ := D.draw_bound (by omega : 0<m) hu hv
  have h₆ := D.dump_bound (by omega : 0<m) hu hv
  change ((D.trays m κ + extra m (planeWidth κ)) + m * D.spare κ) + (D.encode hm hu).length ≤ _
  rw [encode_length]
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃)
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h₄) h₅) h₆)).trans_eq
    (by unfold encodePrice; ring)

end FourierSchur.MainCount.Driver

end
end

-- Main Count Print
section

/-! # Accuracy and uniform generation of count encoding and its adjoint -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

open scoped LinearOccupationSort

namespace Dock

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def address (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (u : Quad) (j : ℕ) :=
  f u.1 u.2.1 u.2.2.1 u.2.2.2 j

theorem first_fast : Fast (fun z : Quad × ℕ => address first z.1 z.2) := by
  have ht := fast_id (α:=Quad × ℕ)
  have hn := ht.fst.fst
  have hb := ht.fst.snd.fst
  have ha := ht.fst.snd.snd.fst
  have hr := ht.fst.snd.snd.snd
  have hj := ht.snd
  exact A2TM.choose (nat_lt.comp (hj.pair hn)) hj
    (A2TM.choose (nat_lt.comp (hj.pair (nplus hn hb))) (nplus hj (nplus ha hr))
      (nat_sub.comp (hj.pair hb)))

theorem second_fast : Fast (fun z : Quad × ℕ => address second z.1 z.2) := by
  have ht := fast_id (α:=Quad × ℕ)
  have hn := ht.fst.fst
  have hb := ht.fst.snd.fst
  have ha := ht.fst.snd.snd.fst
  have hr := ht.fst.snd.snd.snd
  have hj := ht.snd
  exact A2TM.choose (nat_lt.comp (hj.pair hn)) hj
    (A2TM.choose (nat_lt.comp (hj.pair (nplus hn hb))) (nplus hj hr) (nplus hj ha))

theorem first_print {C : ∀ z, Circuit (f z+g z+h z+k z)}
    (hf : Fast f) (hg : Fast g) (hh : Fast h) (hk : Fast k)
    (hC : Uniform parameters (fun z => f z+g z+h z+k z) C) :
    Uniform parameters (fun z => f z+(h z+k z)+g z) (fun z =>
      place (LinearOccupationTransport.layout (f z) (g z) (h z) (k z)) (C z)) := by
  have hw := binary_k C
  have hn := (TMPlaceCore.fast_unsigned.comp (nplus (nplus hf (nplus hh hk)) hg)).apply
    (u:=Prod.fst) hw
  have hu := (hf.pair (hg.pair (hh.pair hk))).apply (u:=Prod.fst) hw
  exact uniform_place (u:=fun z => f z+(h z+k z)+g z) (a:=fun _ => 0) hC
    (fun z => LinearOccupationTransport.layout (f z) (g z) (h z) (k z))
    (fun z => (f z,g z,h z,k z)) (address first) first_fast (fun _ j => first_active j) hn hu

theorem second_print {a u : ℕ → ℕ} {C : ∀ z, Circuit (f z+h z+g z)}
    {s : ∀ z, Model.Layout (u z) (h z) (k z)}
    (hf : Fast f) (hg : Fast g) (hh : Fast h) (hk : Fast k) (ha : Fast a) (hu : Fast u)
    (he : ∀ z i, (s z (.inl i)).val = i.val + a z) (heq : ∀ z, u z = h z+k z)
    (hC : Uniform parameters (fun z => f z+h z+g z) C) :
    Uniform parameters (fun z => f z+u z+g z) (fun z =>
      place (CountAssembly.layout (f z) (g z) (s z)) (C z)) := by
  have hw := binary_k C
  have hn := (TMPlaceCore.fast_unsigned.comp (nplus (nplus hf hu) hg)).apply (u:=Prod.fst) hw
  have hp := (hf.pair (hh.pair (hk.pair ha))).apply (u:=Prod.fst) hw
  exact uniform_place (u:=fun z => f z+u z+g z) (a:=k) hC
    (fun z => CountAssembly.layout (f z) (g z) (s z))
    (fun z => (f z,h z,k z,a z)) (address second) second_fast
    (fun z j => second_active (s z) (he z) (heq z) j) hn hp

end Dock

namespace Route
open NandCompiler (zeros)
variable {u : ℕ → Bool} {x : Labels m} {y : Fin m → BitVec n}

theorem extra_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => extra (f q) (g q)) :=
  nplus (nplus (stableCost_fast hf (bits_compute hf).binary hg)
    (stableCost_fast hf (bits_small.binary.comp hf) hg)) (fast_const 3)

theorem room_fast (hf : Fast f) (hg : Fast g) (hh : Fast h) :
    Fast (fun q => room (f q) (g q) (h q)) :=
  nplus (nplus (src_fast hf hg) (dst_fast hf hg hh)) (extra_fast hf hg)

theorem circuit_print (hf : Fast f) (hg : Fast g) (hh : Fast h) (hm : ∀ q, 2≤f q) :
    Uniform parameters (fun q => room (f q) (g q) (h q))
      (fun q => circuit (hm q) (g q) (h q)) :=
  widen_uniform (codec_print (src_fast hf hg) (dst_fast hf hg hh)
      (forward_print hf hg hh hm) (backward_print hf hg hh hm))
    (room_fast hf hg hh) (fun q => fit (hm q) (g q) (h q))

theorem local_print {C : ∀ q, Circuit (body (f q) (g q) (h q))}
    (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hC : Uniform parameters (fun q => body (f q) (g q) (h q)) C) :
    Uniform parameters (fun q => room (f q) (g q) (h q))
      (fun q => place (layout (f q) (g q) (h q)) (C q)) := by
  have hx := (room_fast hf hg hh).apply (u:=Prod.fst) (binary_k C)
  have hy := TMPlaceCore.fast_unsigned.apply
    (u:=fun z : ℕ × ℕ => room (f z.1) (g z.1) (h z.1)) hx
  exact uniform_place (u:=fun q => room (f q) (g q) (h q))
    (a:=fun q => spectator (f q) (g q) (h q))
    hC (fun q => layout (f q) (g q) (h q))
    (fun q => room (f q) (g q) (h q)) (fun _ j => j)
    (fast_id (α:=ℕ × ℕ)).snd (fun _ _ => rfl) hy hx

end Route

namespace Driver
open Route (extra_fast room_fast dst_fast)
open TMAdjoint (uniform_append uniform_dagger)
variable (D : Driver)

theorem sent_fast (hf : Fast f) (hk : Small k) :
    Fast (fun z => D.sent (f z) (k z)) := nprod hf (D.aux_fast hk)

theorem trays_fast (hf : Fast f) (hk : Small k) :
    Fast (fun z => D.trays (f z) (k z)) :=
  dst_fast hf (planeWidth_fast hk.binary) (D.sent_fast hf hk)

theorem work_fast (hf : Fast f) (hk : Small k) :
    Fast (fun z => D.work (f z) (k z)) :=
  nplus (D.trays_fast hf hk) (extra_fast hf (planeWidth_fast hk.binary))

theorem scratch_fast (hf : Fast f) (hk : Small k) :
    Fast (fun z => D.scratch (f z) (k z)) :=
  nplus (D.work_fast hf hk) (nprod hf (D.spare_fast hk))

theorem shuffled_print (hf : Fast f) (hk : Small k)
    (hm : ∀ q, 2≤f q) (hu : ∀ q, 2≤k q) (hv : ∀ q, bits (f q) ≤ k q+1) :
    Uniform parameters (fun q => Route.room (f q) (planeWidth (k q)) (D.sent (f q) (k q)))
      (fun q => D.shuffled (hm q) (hu q)) := by
  have hv' := planeWidth_fast hk.binary
  have ha := D.sent_fast hf hk
  have hc := Route.circuit_print hf hv' ha hm
  have hd := D.draw_print hf hk (fun q => by have := hm q; omega) hu hv
  have hp := Route.local_print (f:=f) (g:=fun z => planeWidth (k z))
    (h:=fun z => D.sent (f z) (k z)) (C:=fun z => D.draw (m:=f z) (by have := hm z; omega) (hu z))
    hf hv' ha hd
  exact uniform_append (uniform_append hc hp) (uniform_dagger hc)

theorem prepared_print (hf : Fast f) (hk : Small k)
    (hm : ∀ q, 2≤f q) (hu : ∀ q, 2≤k q) (hv : ∀ q, bits (f q) ≤ k q+1) :
    Uniform parameters (fun q => f q*planeWidth (k q)+D.work (f q) (k q)+f q*bits (f q))
      (fun q => D.prepared (hm q) (hu q)) :=
  Dock.first_print
    (f:=fun z => f z*planeWidth (k z)) (g:=fun z => f z*bits (f z))
    (h:=fun z => D.trays (f z) (k z)) (k:=fun z => Route.extra (f z) (planeWidth (k z)))
    (C:=fun z => D.shuffled (hm z) (hu z)) (nprod hf (planeWidth_fast hk.binary)) (nprod hf (bits_compute hf).binary)
    (D.trays_fast hf hk) (extra_fast hf (planeWidth_fast hk.binary))
    (D.shuffled_print hf hk hm hu hv)

theorem encode_print (hf : Fast f) (hk : Small k)
    (hm : ∀ q, 2≤f q) (hu : ∀ q, 2≤k q) (hv : ∀ q, bits (f q) ≤ k q+1) :
    Uniform parameters (fun q => f q*planeWidth (k q)+D.scratch (f q) (k q)+f q*bits (f q))
      (fun q => D.encode (hm q) (hu q)) := by
  have hp := nprod hf (planeWidth_fast hk.binary)
  have hb := nprod hf (bits_compute hf).binary
  have hw := D.work_fast hf hk
  have ht := nprod hf (D.spare_fast hk)
  have hs := D.scratch_fast hf hk
  have hd := D.dump_print hf hk (fun q => by have := hm q; omega) hu hv

  have hl := Dock.second_print
    (f:=fun z => f z*planeWidth (k z)) (g:=fun z => f z*bits (f z))
    (h:=fun z => D.work (f z) (k z)) (k:=fun z => f z*D.spare (k z))
    (u:=fun z => D.scratch (f z) (k z)) (a:=fun _ => 0)
    (C:=fun z => D.prepared (hm z) (hu z))
    (s:=fun q => flat (D.work (f q) (k q)) (f q*D.spare (k q)))
    hp hb hw ht (fast_const 0) hs (fun _ _ => rfl) (fun _ => rfl)
    (D.prepared_print hf hk hm hu hv)
  have hr := Dock.second_print
    (f:=fun z => f z*planeWidth (k z)) (g:=fun z => f z*bits (f z))
    (h:=fun z => f z*D.spare (k z)) (k:=fun z => D.work (f z) (k z))
    (u:=fun z => D.scratch (f z) (k z)) (a:=fun z => D.work (f z) (k z))
    (C:=fun z => D.dump (m:=f z) (by have := hm z; omega) (hu z))
    (s:=fun q => turn (flat (D.work (f q) (k q)) (f q*D.spare (k q))))
    hp hb ht hw hw hs (fun q i => by
      change D.work (f q) (k q) + i.val = i.val + D.work (f q) (k q)
      exact Nat.add_comm _ _) (fun _ => Nat.add_comm _ _) hd
  exact uniform_append hl hr

end Driver

theorem Driver.decode_print (D : Driver) (hf : Fast f) (hk : Small k)
    (hm : ∀ q, 2≤f q) (hu : ∀ q, 2≤k q) (hv : ∀ q, bits (f q) ≤ k q+1) :
    Uniform parameters (fun q => f q*planeWidth (k q)+D.scratch (f q) (k q)+f q*bits (f q))
      (fun q => dagger (D.encode (hm q) (hu q))) :=
  TMAdjoint.uniform_dagger (D.encode_print hf hk hm hu hv)

namespace Driver

variable (D : Driver)

theorem allowances (hm : 2≤m) (hκ : 2≤κ) {A c L : ℝ} (hA : 0 ≤ A) (hL : 1 ≤ L)
    (h : (m:ℝ) ≤ Real.exp (2*c*L)) (hk : CountBudget.slope A c * L ≤ (κ:ℝ)) :
    Fits κ (2^bits m) ∧ 40*OccupationPreparation.step κ^2*(2:ℝ)^bits m ≤ 1/2 ∧
      totalErr m κ ≤ 1 ∧ LinearOccupationParallel.error m κ + totalErr m κ ≤ Real.exp (-A*L) := by
  have he := CountRates.exponential (by omega : 0<m) hL h hk
  have hh := he.trans (Real.exp_le_one_iff.mpr (by nlinarith only [hA,hL]))
  obtain ⟨fit,h₀⟩ := CountBudget.small_binary hκ hh
  have hz := erase_rate hκ m
  have hp : LinearOccupationParallel.error m κ ≤ CountBudget.budget κ (2^bits m)/2 :=
    CountRates.prepare m κ
  exact ⟨fit,h₀,by linarith only [hz,hh],by linarith only [hp,hz,he]⟩

variable {X : Type}

private theorem finish_composition (S : Finset X) (f : X → Bits b) (v : X → Space n)
    (G : Circuit (n+t+b)) (D : Circuit (n+r+b)) (δ ε : ℝ)
    (hg : ∀ α : X → ℂ, ‖run G (∑ x ∈ S, α x • branch (f x) (ket (zeroBits (n+t)))) -
      ∑ x ∈ S, α x • branch (f x) (clean n t (v x))‖ ≤ δ * Real.sqrt (∑ x ∈ S, ‖α x‖^2))
    (hd : ∀ α : X → ℂ, ‖run D (∑ x ∈ S, α x • branch (f x) (clean n r (v x))) -
      ∑ x ∈ S, α x • branch (zeroBits b) (clean n r (v x))‖ ≤ ε * Real.sqrt (∑ x ∈ S, ‖α x‖^2))
    (K : Circuit (n+(t+r)+b))
    (hK : K = place (CountAssembly.layout n b (flat t r)) G ++
      place (CountAssembly.layout n b (turn (flat t r))) D)
    (θ : ℝ) (hθ : δ+ε ≤ θ) (α : X → ℂ) :
    ‖run K (∑ x ∈ S, α x • branch (f x) (ExactThree.ket (zeroBits (n+(t+r))))) -
        branch (zeroBits b) (clean n (t+r) (∑ x ∈ S, α x • v x))‖ ≤
          θ * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by
  subst K
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hθ (Real.sqrt_nonneg _))
  exact MainCount.compose S f v G D δ ε hg hd α

attribute [local irreducible] shuffled prepared dump
set_option maxHeartbeats 180000 in
theorem physical (hm : 2≤m) (hκ : 2≤κ) {A c L : ℝ} (hA : 0 ≤ A) (hL : 1 ≤ L)
    (h : (m:ℝ) ≤ Real.exp (2*c*L)) (hk : CountBudget.slope A c * L ≤ (κ:ℝ))
    (S : Finset (Labels m)) (hv : ∀ x ∈ S, valid x) (α : Labels m → ℂ) :
    ‖run (D.encode hm hκ)
      (∑ x ∈ S, α x • branch (label x)
        (ExactThree.ket (zeroBits (m*planeWidth κ + D.scratch m κ)))) -
      branch (zeroBits (m*bits m)) (clean (m*planeWidth κ) (D.scratch m κ)
        (∑ x ∈ S, α x • output κ x))‖ ≤
      Real.exp (-A*L) * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by
  have ha := allowances hm hκ hA hL h hk
  have fit := ha.1
  have h₀ := ha.2.1
  have hs := ha.2.2.1
  have ht := ha.2.2.2
  have hpos : 0 < m := lt_of_lt_of_le (by decide) hm
  have hh := finish_composition (n:=m*planeWidth κ) (b:=m*bits m) (t:=D.work m κ)
    (r:=m*D.spare κ) S label (output κ)
    (D.prepared hm hκ) (D.dump hpos hκ) (LinearOccupationParallel.error m κ)
    (totalErr m κ) (D.prepared_run hm hκ fit S hv) (D.dump_run hpos hκ fit h₀ hs S)
    (D.encode hm hκ) rfl (Real.exp (-A*L)) ht α
  exact hh

end Driver

end FourierSchur.MainCount

end
end

-- Main Install Calibrate
section

/-! The grouped clock uses the actual ordered tensor program on its own wires.
The sole order change in the proof is conjugation of a gate list, undone by
the inverse relabeling. There is no ambient-space operator estimate here. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.MainInstall
open Model Model.Generation EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open Dispatch.Coordinate.Inline (Valid)
open Binary.Order (ordered physical_room logical)
open Device (cap)
open Fan.Request (depth level)
open ClockLift.Request (capacity allowance accurate)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open SmallEraseTM (parameters)
variable {A a ε : ℝ} {z N : ℕ} {T : Circuit N}

theorem accurate_iff (A a : ℝ) (hL : 240 ≤ level z) (T : Circuit N) :
    accurate A a z hL T ↔ Valid (cap z) (depth A a z) T (allowance A a z) := by
  constructor
  · rintro ⟨hw,C,hC,rfl⟩
    exact Dispatch.Coordinate.Inline.encode (cap z) hC
  · rintro ⟨hw,hC⟩
    let e := Deploy.order (capacity z) (depth A a z)
    exact ⟨physical_room e.symm hw,logical e hw T,hC,Echo.inverse_order e hw T⟩

theorem weaken {d b : ℕ} {hb : 2 ≤ b} {δ : ℝ}
    (hv : Valid hb d T ε) (h : ε ≤ δ) : Valid hb d T δ := by
  obtain ⟨hw,hs⟩ := hv
  exact ⟨hw,fun x => le_trans (hs x) h⟩

theorem valid_at {d b : ℕ} {hb : 2 ≤ b} (hε : ε ≤ allowance A a z)
    (hb' : b = capacity z) (hd : d = depth A a z) (hv : Valid hb d T ε)
    (hL : 240 ≤ level z) : accurate A a z hL T := by
  have h : Valid hb d T (allowance A a z) := weaken (hb:=hb) (d:=d) hv hε
  subst b d
  exact (accurate_iff A a hL T).mpr h

theorem insert (hL : 240 ≤ level z) (hε : ε ≤ allowance A a z)
    (hv : let d := depth A a z
          MainTensor.acts ((capacity z)^2) (Deploy.fractionAt d+3) (Deploy.fractionAt d)
            (cap z) T ε) : accurate A a z hL T :=
  valid_at (hb:=cap z) (d:=depth A a z) hε rfl rfl
    (MainTensor.valid (ha:=cap z) (d:=depth A a z) hv) hL

theorem calibrate {Z : DigitalPulse.Arithmetic.Request → ℤ}
    (hZ : ClockLift.Request.valid Z) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (ClockLift.Request.target A a) (level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*level z))
    (hε : ε ≤ allowance A a z)
    (hv : let d := depth A a z
          MainTensor.acts ((capacity z)^2) (Deploy.fractionAt d+3) (Deploy.fractionAt d)
            (cap z) T ε) :
    ClockLift.Request.guaranteed Z A a z H.1 T :=
  ClockLift.Request.calibrate hZ ha hA z H hD T (insert H.1 hε hv)

end FourierSchur.MainInstall

end
end

-- Main Tensor Shears
section

/-! The common ordered-register interface of the two shear implementations.
The Horner implementation is installed by MainTensorStandard. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open MainCount (Driver)
open MainShearEnd (modes)
open ShearGatesBudget (parameter)
open LinearOccupationSort (bits)
open ElementarySize (IsPolynomial)
open ShearEndEncoder (threshold)
open scoped Classical

structure Shears (τ : ℝ) where
  shearWidth (D : Driver) {a p κ : ℕ} (ha : 2 ≤ a) (hp : 0 < p) (hk : 2 ≤ κ) (l d : ℕ) : ℕ
  shear (D : Driver) {a p κ : ℕ} (ha : 2 ≤ a) (hp : 0 < p) (hk : 2 ≤ κ) (l d : ℕ) :
    Circuit (shearWidth D ha hp hk l d)
  shear_ok (D : Driver) {a p κ L : ℕ} [NeZero L] {A c R : ℝ}
      (ha : 2 ≤ a) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) (hl : L ≤ a^2)
      (hA : 0 ≤ A) (hL : 1 ≤ R) (hn : (a:ℝ) ≤ Real.exp (c*R))
      (he : threshold A c * R ≤ (κ:ℝ)) :
    shearAction L p d ha (shear D ha hp hk L d) (Real.exp (-A*R))
  shear_cost (D : Driver) (hτ : Rank.omega < τ) :
    ∃ P, IsPolynomial P ∧ ∀ a p κ L d (ha : 2≤a) (hp : 0<p) (hk : 2≤κ),
      L≤a^2 → d≤p → bits (modes a) ≤ κ+1 →
      ((shearWidth D ha hp hk L d + (shear D ha hp hk L d).length : ℕ):ℝ) ≤
        (a:ℝ)^τ * (P (parameter a p κ):ℝ)
  shearWidth_fast (D : Driver) {l f u e r : ℕ → ℕ} (hL : Fast l) (hf : Fast f)
      (hp : Small u) (hκ : Small e) (hd : Small r)
      (ha : ∀ i, 2≤f i) (h₁ : ∀ i, 0<u i) (hk : ∀ i, 2≤e i) :
    Fast (fun i => shearWidth D (ha i) (h₁ i) (hk i) (l i) (r i))
  shear_print (D : Driver) {l f u e r : ℕ → ℕ} (hL : Fast l) (hf : Fast f)
      (hp : Small u) (hκ : Small e) (hd : Small r)
      (ha : ∀ i, 2≤f i) (h₁ : ∀ i, 0<u i) (hk : ∀ i, 2≤e i)
      (hv : ∀ i, bits (modes (f i)) ≤ e i+1) :
    Uniform parameters (fun i => shearWidth D (ha i) (h₁ i) (hk i) (l i) (r i))
      (fun i => shear D (ha i) (h₁ i) (hk i) (l i) (r i))

def Shears.Compact {τ : ℝ} (F : Shears τ) (D : Driver) : Prop :=
  ∃ P, IsPolynomial P ∧ ∀ a p κ L d (ha : 2≤a) (hp : 0<p) (hk : 2≤κ),
    L≤a^2 → d≤p → bits (modes a) ≤ κ+1 →
    F.shearWidth D ha hp hk L d ≤ a^2 * P (parameter a p κ)

end FourierSchur.MainTensor

end
end
