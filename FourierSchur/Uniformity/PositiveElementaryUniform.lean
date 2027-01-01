import FourierSchur.Uniformity.PositiveElementaryValues
import FourierSchur.CircuitAssembly.Dyadic
import FourierSchur.ExteriorPowers.WireOperations
import FourierSchur.PulseCircuits.WireRows
import FourierSchur.Uniformity.DenseIOLayoutMap
import FourierSchur.Gaussian.CutoffCircuit
import FourierSchur.AlphabetCircuits.ActiveKeysAmplitude
import FourierSchur.PulseCircuits.VisitAlgorithm
import FourierSchur.AlphabetCircuits.ActiveKeysJoint

-- Small Uniform Chronology Positive Elementary Uniform
section

/-! # Clean reversible circuits and Definition 2.1 printers for the four grid operations

Even for a binary input L, the output gate count pays for materializing a unary
copy of L. This permits the exact rational coefficients to be computed by the
uniform machine without extra advice. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open BitCircuit (code)
open NandCompiler (join)
open CBuildFixed (w Word)

namespace PositiveElementary
variable {n m : ℕ} {X : Bits n} {Y : Bits m}

def gateRoom (F : BinaryMap n m) := n+m+F.count+3
def gridCircuit (F : BinaryMap n m) : Circuit (gateRoom F) := mapEmit F le_rfl

theorem physical_fee (F : BinaryMap n m) :
    m ≤ (gridCircuit F).length ∧ (gridCircuit F).length ≤ 12*F.count+m :=
  window_cost (bridgeSlot F (N:=gateRoom F) le_rfl) F.safe F.ready

theorem physical_clean {F : BinaryMap n m} (h : ComputesBits F X Y) :
    run (gridCircuit F) (basisPad (gateRoom F) X) = basisPad (gateRoom F) (join X Y) := by
  have ha : n ≤ gateRoom F := by unfold gateRoom; omega
  have hb : n+m ≤ gateRoom F := by unfold gateRoom; omega
  rw [basisPad_eq ha,basisPad_eq hb]
  exact transfer_clean
    (window_transfer (bridgeSlot F (N:=gateRoom F) le_rfl) F.safe F.ready h)
    (Nat.le_add_right ..) ha hb

theorem physical_print {u v : ℕ → ℕ} {F : ∀ a, BinaryMap (u a) (v a)}
    (hu : Fast u) (hv : Fast v) (hf : BinaryPrinted F) :
    Uniform parameters (fun a => gateRoom (F a)) (fun a => gridCircuit (F a)) :=
  mapEmit_print hu hv (nplus (nplus (nplus hu hv) hf.count) (fast_const 3)) hf (fun _ => le_rfl)

theorem unary_print {F : ∀ L, BinaryMap (w L) (w L)}
    (hf : ∀ {L : ℕ → ℕ}, Small L → BinaryPrinted (fun a => F (L a))) :
    Uniform parameters (fun L => gateRoom (F L)) (fun L => gridCircuit (F L)) := by
  have hw := (grid_fast unaryValue_small.binary).1
  apply uniform_unary (f:=id) (w:=fun _ L => gateRoom (F L)) (B:=fun _ L => gridCircuit (F L)) fast_id
  · intro L
    have he : L ≤ w L := by
      unfold w CBuildFixed.p
      nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) L]
    exact he.trans (physical_fee (F L)).1
  · exact physical_print hw hw (hf unaryValue_small)

open ElementarySize (IsPolynomial const)

theorem physical_cost {u v : ℕ → ℕ} {F : ∀ L, BinaryMap (u L) (v L)}
    (hu : IsPolynomial u) (hv : IsPolynomial v)
    (hf : IsPolynomial (fun L => (F L).count)) :
    IsPolynomial (fun L => gateRoom (F L)) ∧
      ∃ P : Polynomial ℕ, ∀ L, (gridCircuit (F L)).length ≤ P.eval L := by
  refine ⟨((hu.add hv).add hf).add (const 3),?_⟩
  obtain ⟨P,hP⟩ := ((const 12).mul hf).add hv
  exact ⟨P, fun L => (physical_fee (F L)).2.trans_eq (hP L).symm⟩

end PositiveElementary

open PositiveElementary (gateRoom gridCircuit physical_fee physical_cost physical_clean physical_print
  unary_print grid_poly grid_fast)

theorem positiveLog_uniform :
    Uniform parameters (fun L => gateRoom (positiveLogMap L)) (fun L => gridCircuit (positiveLogMap L)) :=
  unary_print (F:=positiveLogMap) positiveLogMap_print

theorem positiveExp_uniform :
    Uniform parameters (fun L => gateRoom (positiveExpMap L)) (fun L => gridCircuit (positiveExpMap L)) :=
  unary_print (F:=positiveExpMap) positiveExpMap_print

theorem positiveInv_uniform :
    Uniform parameters (fun L => gateRoom (positiveInv L)) (fun L => gridCircuit (positiveInv L)) :=
  physical_print (grid_fast fast_id).1 (grid_fast fast_id).1 (positiveInv_print_fast fast_id)

theorem positiveMul_uniform :
    Uniform parameters (fun L => gateRoom (positiveMul L)) (fun L => gridCircuit (positiveMul L)) :=
  physical_print (nplus (grid_fast fast_id).1 (grid_fast fast_id).1)
    (grid_fast fast_id).1 (positiveMul_print_fast fast_id)

theorem positiveLog_clean (L : ℕ) (x : Word L) :
    run (gridCircuit (positiveLogMap L)) (basisPad (gateRoom (positiveLogMap L)) (code x)) =
      basisPad (gateRoom (positiveLogMap L)) (join (code x) (code (positiveLogWord L x))) :=
  physical_clean (positiveLogMap_run L x)

theorem positiveExp_clean (L : ℕ) (x : Word L) :
    run (gridCircuit (positiveExpMap L)) (basisPad (gateRoom (positiveExpMap L)) (code x)) =
      basisPad (gateRoom (positiveExpMap L)) (join (code x) (code (positiveExpWord L x))) :=
  physical_clean (positiveExpMap_run L x)

theorem positiveInv_clean (L : ℕ) (x : Word L) :
    run (gridCircuit (positiveInv L)) (basisPad (gateRoom (positiveInv L)) (code x)) =
      basisPad (gateRoom (positiveInv L)) (join (code x) (code (CBuildFixed.invWord L x))) :=
  physical_clean (positiveInv_run L x)

theorem positiveMul_clean (L : ℕ) (x y : Word L) :
    run (gridCircuit (positiveMul L)) (basisPad (gateRoom (positiveMul L)) (join (code x) (code y))) =
      basisPad (gateRoom (positiveMul L)) (join (join (code x) (code y)) (code (ElementaryFixed.mul x y))) :=
  physical_clean (positiveMul_run L x y)

end FourierSchur.SmallUniform

end
end

-- Pulse Slot Wire Deploy
section

/-! Correctness for exactly the circuits emitted at the paired public key, including both orientations. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open PulseGrid
open OriginalAlphabet.PulseAddress OriginalAlphabet.PulseAddress.Bank
open WithBank (aim aim_le)
open Visit.Printer (upper upper_fast)
open QueryPulseThreshold (callBits)
open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open SmallUniform (indexed)
open GridPrinter.Request (key parse_key)

variable {U : Bool → ℕ → ℕ}
def good (Z : Circuit s) (A : ℝ) (r z : ℕ)
    (V : ∀ i z, ℕ → Circuit (dataWidth (sites z) (high z) (low z)+U i z)) : Prop :=
  let K := sites z
  let L := height z
  let D := ambient z
  let a := budget A r
  allSizes a 1 ≤ L ∧
  dataWidth K (high z) (low z) ≤ bound K L a 1 ∧
  ∃ hc : Restrict.Fits (high z) (low z) K (cutoff z) D,
    ∀ i, valid (u:=U i z) (b:=supplyBits A r z) Z (Visit.controls K L D-1)
      (count K L D a 1 i) (bound K L a 1)
      (cutoff_fits z) (ambient_fits z) hc i (Real.exp (-(a+1+1)*L)) (fun j => V i z j.val)

theorem output_valid (hA : 0 ≤ A) {z : ℕ}
    {V : ∀ i z, ℕ → Circuit (dataWidth (sites z) (high z) (low z)+U i z)}
    (h : good (U:=U) Z A r z V) :
    inOrder Z (output (U:=U) hA r V z) (precision A r z)
      (sites z) (ambient z) (cutoff z) (height z) (budget A r) 1 := by
  obtain ⟨ht,hn,hc,hv⟩ := h
  exact driver_valid (A:=budget A r) (C:=1) (I:=precision A r) (J:=sites) (P:=high) (W:=low)
    (T:=cutoff) (levels:=height) (U:=U) (V:=V)
    (fun z => (precision_lt hA r z).le) sites_pos cutoff_fits z (ambient_fits z) hc
    ht (precision_lt hA r z) hn hv

theorem retarget {z : ℕ} {F : Circuit N}
    (h : inOrder Z F (precision A r z) (sites z) (ambient z) (cutoff z)
      (height z) (budget A r) 1)
    (e : height z = L ∧ ambient z = D ∧ sites z = K ∧ cutoff z = j) :
    inOrder Z F (callBits L (A+4+6) 1 r) K D j L (budget A r) 1 := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := e
  exact h

theorem output_key (hA : 0 ≤ A) (hL : 1 ≤ L) (hk : 0 < K) (hj : j ≤ D)
    {V : ∀ i z, ℕ → Circuit (dataWidth (sites z) (high z) (low z)+U i z)}
    (h : good (U:=U) Z A r (Nat.pair (key (0,0,K,D,L-1)) j) V) :
    inOrder Z (output (U:=U) hA r V (Nat.pair (key (0,0,K,D,L-1)) j))
      (callBits L (A+4+6) 1 r) K D j L (budget A r) 1 := by
  exact retarget (A:=A) (r:=r) (z:=Nat.pair (key (0,0,K,D,L-1)) j)
    (F:=output (U:=U) hA r V (Nat.pair (key (0,0,K,D,L-1)) j))
    (output_valid (Z:=Z) (U:=U) (V:=V) (r:=r) hA h) (unpack_key hL hk hj)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Small Uniform Chronology Fisher Sparse Zero
section

/-! # Uniform output for zero-bit words, including the singleton permutation -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

open Polynomial (eval_add eval_X eval_C)
open NandCompiler (join)

theorem fsZero_extend {W : ℕ → ℕ} {D : ∀ w, Circuit (W w)}
    (h0 : D 0 = []) (hg : Small g)
    (hu : ∀ f : ℕ → ℕ, Small f → (∀ q, 0<f q) →
      Uniform parameters (fun q => W (f q)) (fun q => D (f q))) :
    Uniform parameters (fun q => W (g q)) (fun q => D (g q)) := by
  let f := fun q => max (g q) 1
  have hf : Small f := small_of_cap (max_fast hg.binary (fast_const 1))
    (hg.add (Small.const 1)) (fun q => by unfold f;omega)
  let C := fun q => D (f q)
  let E := fun q => D (g q)
  obtain ⟨y,hy,h₁⟩ := (uniform_iff parameters C).mp (hu f hf (fun q => by unfold f;omega))
  have hY : Writes (charge parameters E) (query parameters) y := by
    refine hy.reindex id (Polynomial.X+Polynomial.C (D 1).length) ?_
    intro t
    rw [eval_add,eval_X,eval_C]
    simp only [charge,id,C,E,f]
    by_cases h : 0<g t.1
    · rw [max_eq_left h]
      omega
    · rw [max_eq_right (by omega)]
      omega
  have ha := (nat_lt.comp ((fast_const 0).pair hg.binary)).apply (u:=Prod.fst) (binary_k E)
  have hu := EffectiveLibraryInteger.tuple (f:=fun t : ℕ × ℕ => decide (0<g t.1))
    (g:=y) ha hY
  have h := fast_id (α:=Bool × Tape)
  have ho := (h.fst.branch h.snd (fast_const (unsigned (W 0)))).apply
    (u:=fun t : ℕ × ℕ => (decide (0<g t.1),y t)) hu
  apply (uniform_iff parameters E).mpr
  refine ⟨fun t => if decide (0<g t.1) then y t else unsigned (W 0),ho,?_⟩
  intro t
  by_cases h : 0<g t.1
  · have hh := h₁ t
    unfold describes at hh
    dsimp only [C,f] at hh
    rw [max_eq_left (show 1 ≤ g t.1 from h)] at hh
    simpa only [describes,E,h,decide_true,if_true] using hh
  · have hz : g t.1 = 0 := by omega
    unfold describes
    dsimp only [E]
    rw [hz,h0]
    exact ⟨[],.nil,by simp⟩

theorem fsZero_run {x y : Bits 0} {C : Circuit N} (h : C = []) :
    run C (basisPad N x) = basisPad N y := by
  have e : x=y := funext fun i => Fin.elim0 i
  rw [e,h]
  rfl

theorem fisherSparse_zero : fisherSparse 0 = [] := rfl

end FourierSchur.SmallUniform

end
end

-- Pulse Slot Wire Literal
section

/-! A shared physical device at the selected accuracy for both the state model and the contiguous machine layout. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open PulseGrid
open OriginalAlphabet.PulseAddress OriginalAlphabet.PulseAddress.Bank
open WithBank (aim aim_le)
open Visit.Printer (upper upper_fast)
open QueryPulseThreshold (callBits)
open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open SmallUniform (indexed)
open GridPrinter.Request (key parse_key)

open Visit.Printer (Outputs)
variable {σ : ℝ}

theorem literal (hσ : Rank.omega < σ) (hA : 0 ≤ A) (r : ℕ) :
    let a := budget A r
    ∃ Q : Bool → All.clocks (Tape.inner (requested (A+4) r+1)) (growth 1),
      (∀ i, Outputs a 1 i (Q i)) ∧
    ∃ F G : ℝ, ∃ t E : ℕ, 0 < F ∧ 0 < G ∧
      ∀ x, let K := upper x
           let L := All.L x
           let D := All.d x
           allSizes a 1 ≤ L → ∀ hx : 0 < K, 1 ≤ D →
        (K:ℝ) ≤ Real.exp L → (D:ℝ) ≤ Real.exp L →
        receipts a 1 Q x hx ∧
        ∃ s, ∃ Z : Circuit s, installed Z K L D a 1 σ F G t E ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ D →
            ∃ N, ∃ V : Circuit N, inOrder Z V (callBits L (A+4+6) 1 r) K D j L a 1 := by
  intro a
  have h0 : 0 ≤ A+4 := by linarith
  have ha := request_pos h0 r
  obtain ⟨_,Q,hQ,F,G,t,E,hF,hG,H⟩ := common_device hσ ha 1
  refine ⟨Q,hQ,F,G,t,E,hF,hG,?_⟩
  intro x K L D ht hk hd hK hD
  have hL : 1 ≤ L := (by decide : 1 ≤ 240).trans (interaction_ready ht).1
  have hD' : (D:ℝ) ≤ Real.exp (1*L) := by rwa [one_mul]
  have hK' : (K:ℝ) ≤ Real.exp (1*L) := by rwa [one_mul]
  obtain ⟨s,Z,hZ,hs,v,hv,hp⟩ := H x ht hk hd hD' hK'
  let w := Moments.groupBits K (bits L countPower D)
  let p := bits L countPower D - w
  have hg : 2^p = Moments.groupCount K (bits L countPower D) := rfl
  have hr : 2^w = Moments.groupSize K (bits L countPower D) := rfl
  refine ⟨⟨v,hv⟩,s,Z,⟨hZ,hs,?_⟩,?_⟩
  · intro b hb
    refine ⟨(hp b hb).1,?_⟩
    intro j hj hj'
    exact packed hg hr ht hD' ((hp b hb).2 p w j hg hr hj hj')
  · intro j hj hj'
    have hb := table_room h0 (le_refl 1) hL (aim_le (requested (A+4) r) (growth 1))
    exact concrete (hj'.trans (width_le hg hr)) ((hp _ hb).2 p w j hg hr hj hj')

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Small Uniform Chronology Fisher Sparse All
section

/-! # Full binary shift parameters, including the zero-width permutation -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

open NandCompiler (join)

theorem fsCodec_lower (F : BinaryMap n m) (G : BinaryMap m n) : m ≤ (codec F G).length := by
  rw [codec,bridge_length _ G.pos]
  exact Nat.le_add_left _ _

theorem fisherSparse_run_all (s : Fisher.Labels w) (y : Fisher.Distances s.val) :
    run (fisherSparse w) (basisPad (fisherSparseWidth w)
      (join (cosetVector (Fisher.reflect s.val)) (cosetVector (fun i => (y i).val)))) =
    basisPad (fisherSparseWidth w) (join (cosetVector s.val)
      (cosetVector (fun i => (Fisher.permute s.val s.property y).val i))) := by
  by_cases h : 0<w
  · exact fisherSparse_run h s y
  · obtain rfl : w=0 := by omega
    exact fsZero_run fisherSparse_zero

theorem fisherSparse_reverse_all (s : Fisher.Labels w) (y : Fisher.Distances s.val) :
    run (dagger (fisherSparse w)) (basisPad (fisherSparseWidth w)
      (join (cosetVector s.val) (cosetVector (fun i => (Fisher.permute s.val s.property y).val i)))) =
    basisPad (fisherSparseWidth w)
      (join (cosetVector (Fisher.reflect s.val)) (cosetVector (fun i => (y i).val))) :=
  undo_action (fisherSparse_run_all s y)

theorem fisherSparse_lower (w : ℕ) : w ≤ (fisherSparse w).length := by
  by_cases h : 0<w
  · have hu : w ≤ fsPair w :=
      (Nat.le_mul_of_pos_left w (Nat.two_pow_pos _)).trans (Nat.le_add_right _ _)
    rw [fisherSparse_eq h]
    exact hu.trans (fsCodec_lower _ _)
  · omega

theorem fisherSparse_print_all (hw : Fast g) :
    Uniform parameters (fun q => fisherSparseWidth (g q)) (fun q => fisherSparse (g q)) :=
  uniform_unary (w:=fun _ => fisherSparseWidth) (B:=fun _ => fisherSparse)
    hw (fun q => fisherSparse_lower (g q)) (fsZero_extend (D:=fisherSparse)
      fisherSparse_zero unaryValue_small (fun _ => fisherSparse_print))

theorem fisherSparse_reverse_print_all (hw : Fast g) :
    Uniform parameters (fun q => fisherSparseWidth (g q)) (fun q => dagger (fisherSparse (g q))) :=
  TMAdjoint.uniform_dagger (fisherSparse_print_all hw)

theorem fisherSparse_bound_all (w : ℕ) :
    (fisherSparse w).length ≤ 1000000*2^w*(w+1)^5 ∧
    fisherSparseWidth w ≤ 1000000*2^w*(w+1)^5 := by
  by_cases h : 0<w
  · exact fisherSparse_bound h
  · obtain rfl : w=0 := by omega
    simp only [fisherSparse_zero,List.length_nil,fisherSparseWidth,fsPair,fsSize,fsToPrice,
      fsFromPrice,fsPrefix,fsFlipFee,diffFee,sumFee,fsInvPrice,fsFwdPrice,Nat.mul_zero]
    decide

end FourierSchur.SmallUniform

end
end

-- Pulse Slot Wire Literal Key
section

/-! A shared physical device at the selected accuracy for both the state model and the contiguous machine layout. -/
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open PulseGrid
open OriginalAlphabet.PulseAddress OriginalAlphabet.PulseAddress.Bank
open WithBank (aim aim_le)
open Visit.Printer (upper upper_fast)
open QueryPulseThreshold (callBits)
open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open SmallUniform (indexed)
open GridPrinter.Request (key parse_key)

open Visit.Printer (Outputs)
variable {σ : ℝ}

def bothPresent (K L D r : ℕ) (A σ F G : ℝ) (t E : ℕ) :=
  ∃ s, ∃ Z : Circuit s, installed Z K L D (budget A r) 1 σ F G t E ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ D →
      ∃ N, ∃ V : Circuit N, inOrder Z V (callBits L (A+4+6) 1 r) K D j L (budget A r) 1

theorem literal_key (hσ : Rank.omega < σ) (hA : 0 ≤ A) (r : ℕ) :
    let a := budget A r
    ∃ Q : Bool → All.clocks (Tape.inner (requested (A+4) r+1)) (growth 1),
      (∀ i, Outputs a 1 i (Q i)) ∧
    ∃ F G : ℝ, ∃ t E : ℕ, 0 < F ∧ 0 < G ∧
      ∀ L ≥ allSizes a 1, ∀ K D : ℕ, 0 < K → 1 ≤ D →
        (K:ℝ) ≤ Real.exp L → (D:ℝ) ≤ Real.exp L →
        (∃ hx, receipts a 1 Q (key (0,0,K,D,L-1)) hx) ∧
        bothPresent K L D r A σ F G t E := by
  intro a
  obtain ⟨Q,hQ,F,G,t,E,hF,hG,H⟩ := literal hσ hA r
  refine ⟨Q,hQ,F,G,t,E,hF,hG,?_⟩
  intro L ht K D hk hd hK hD
  have hL : 1 ≤ L := (by decide : 1 ≤ 240).trans (interaction_ready ht).1
  obtain ⟨eK,eD,eL⟩ := request hL K D
  have ex : 0 < upper (key (0,0,K,D,L-1)) := by rwa [eK]
  obtain ⟨hc,hz⟩ := H (key (0,0,K,D,L-1)) (by rw [eL]; exact ht) ex
    (by rwa [eD]) (by rwa [eK,eL]) (by rwa [eD,eL])
  refine ⟨⟨ex,hc⟩,?_⟩
  have h : bothPresent (upper (key (0,0,K,D,L-1))) (All.L (key (0,0,K,D,L-1)))
      (All.d (key (0,0,K,D,L-1))) r A σ F G t E := hz
  rw [eK,eD,eL] at h
  exact h

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Small Uniform Chronology Fisher Sparse Product Rows
section

/-! # A standalone single-register realization of the Fisher–Yates product -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

open NandCompiler (join zeros)

def fsBare (w : ℕ) := fsSize w + 1

theorem fsBare_inputs (w : ℕ) : Available (fsBare w+2) (2^w) w (wordAt 0 w) :=
  lift_bank (wordAt_before _ _ _) (by unfold fsBare fsSize; omega)

def fsOutPort (w : ℕ) (X : DataBank) :=
  joinAt (fsSize w) (interleave w X) (fixedWord (fsBare w) 0)

theorem fsOutPort_before (hz : fsBare w+2≤n) (ha : Available n (2^w) w X) :
    Accepts n (fsBare w) (fsOutPort w X) :=
  join_safe (interleave_safe ha) ((fixedWord_safe _ _ _).weaken hz)

theorem fsOutPort_read {y : Vec w} (hz : FixedPair v (fsBare w)) (hy : WordBank v X y) :
    Reads v (fsOutPort w X) (join (cosetVector y) (zeros 1)) :=
  (fsVector_write hy).joined
    (fun i => ((fixedWord_run hz 0 1) _ i.isLt).trans (Nat.testBit_lt_two_pow (Nat.two_pow_pos _)))

def fsDirect (w : ℕ) : BinaryMap (fsBare w) (fsBare w) where
  count := 2 + fsFwdPrice w
  rows := concatAt 2 firstPair (fsFwd (fsBare w+2) w (fsBare w) (wordAt 0 w))
  out := fsOutPort w (fsFwdBank (fsBare w+2) w (fsBare w) (wordAt 0 w))
  pos := Nat.succ_pos _
  safe := concat_safe (firstPair_safe _) (fsFwd_safe le_rfl (fsBare_inputs w))
  ready := by
    rw [← Nat.add_assoc]
    exact fsOutPort_before (Nat.le_add_right ..) (fsFwd_before le_rfl (fsBare_inputs w))

def fsRetract (w : ℕ) : BinaryMap (fsBare w) (fsBare w) where
  count := 2 + fsInvPrice w
  rows := concatAt 2 firstPair (fsInvRows (fsBare w+2) w (fsBare w) (wordAt 0 w))
  out := fsOutPort w (fsInvBank (fsBare w+2) w (wordAt 0 w))
  pos := Nat.succ_pos _
  safe := concat_safe (firstPair_safe _) (fsInv_safe le_rfl (fsBare_inputs w))
  ready := by
    rw [← Nat.add_assoc]
    exact fsOutPort_before (Nat.le_add_right ..) (fsInv_before (fsBare_inputs w))

theorem fsDirect_correct (y : Vec w) :
    ComputesBits (fsDirect w) (join (cosetVector y) (zeros 1))
      (join (cosetVector (fsMap y)) (zeros 1)) := by
  intro v hv hr
  obtain ⟨ha,hb⟩ := concat_run hr
  have hz := firstPair_run ha
  exact fsOutPort_read hz (fsFwd_action hz (fsVector_read (at_join.mp hv).1) hb)

theorem fsRetract_correct {y : Vec w} (hy : Valid y) :
    ComputesBits (fsRetract w) (join (cosetVector (fsMap y)) (zeros 1))
      (join (cosetVector y) (zeros 1)) := by
  intro v hv hr
  obtain ⟨ha,hb⟩ := concat_run hr
  have hz := firstPair_run ha
  exact fsOutPort_read hz (fsInv_action hy hz (fsVector_read (at_join.mp hv).1) hb)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Product Gate
section

/-! # The standalone reversible Fisher–Yates circuit and its exact inverse -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

open NandCompiler (join zeros)

def fisherProductWidth (w : ℕ) :=
  fsBare w + fsBare w + (2+fsFwdPrice w) + (2+fsInvPrice w) + 3
def fisherProduct (w : ℕ) : Circuit (fisherProductWidth w) :=
  codec (fsDirect w) (fsRetract w)

theorem fisherProduct_fit (w : ℕ) : 2^w*w ≤ fisherProductWidth w := by
  unfold fisherProductWidth fsBare fsSize
  omega

theorem fisherProduct_run {y : Vec w} (hy : Valid y) :
    run (fisherProduct w) (basisPad (fisherProductWidth w) (cosetVector y)) =
      basisPad (fisherProductWidth w)
        (cosetVector (fun i => Fisher.block y 0 (2^w) i)) := by
  have hn : 2^w*w+1 ≤ fisherProductWidth w :=
    (Nat.le_add_right ..).trans (bridgeSpan (fsDirect w) (fsRetract w))
  rw [← basisPad_trailing (cosetVector y) 1,
    ← basisPad_trailing (cosetVector (fun i => Fisher.block y 0 (2^w) i)) 1,
    basisPad_eq hn,basisPad_eq hn]
  exact codec_run (fsDirect_correct y) (fsRetract_correct hy)

theorem fisherProduct_reverse {y : Vec w} (hy : Valid y) :
    run (dagger (fisherProduct w)) (basisPad (fisherProductWidth w)
      (cosetVector (fun i => Fisher.block y 0 (2^w) i))) =
    basisPad (fisherProductWidth w) (cosetVector y) :=
  undo_action (fisherProduct_run hy)

theorem fisherProduct_lower (w : ℕ) : w ≤ (fisherProduct w).length := by
  have hu : w≤fsBare w :=
    (Nat.le_mul_of_pos_left w (Nat.two_pow_pos _)).trans (Nat.le_add_right _ _)
  exact hu.trans (fsCodec_lower (fsDirect w) (fsRetract w))

theorem fisherProduct_bound (w : ℕ) :
    (fisherProduct w).length ≤ 1000000*2^w*(w+1)^5 ∧
    fisherProductWidth w ≤ 1000000*2^w*(w+1)^5 := by
  have he : (fisherProduct w).length ≤
      12*((2+fsFwdPrice w)+(2+fsInvPrice w))+fsBare w+2*fsBare w :=
    codec_fee (fsDirect w) (fsRetract w)
  have h₁ := fsInvPrice_le w
  have h₂ := fsFwdPrice_le w
  have h₃ := (fsShort_le w).2
  have hp : 0<2^w*(w+1)^5 := by positivity
  unfold fisherProductWidth
  unfold fsPair at h₃
  unfold fsBare at he ⊢
  simp only [Nat.mul_assoc] at h₁ h₂ h₃ ⊢
  constructor
  · exact he.trans (by omega)
  · omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Uniform
section

/-! # Uniform standalone permutation product with padding to arbitrary lengths -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

theorem fsBare_fast (hw : Small g) : Fast (fun q => fsBare (g q)) :=
  nplus (fsSize_fast hw) (fast_const 1)

theorem fsOutPort_fast (hw : Small g) (hs : BinaryBank S) :
    TableBits (fun q => fsOutPort (g q) (S q)) :=
  fun {_} hi => joinAt_fast (fsSize_fast hw) (interleave_fast hw.binary hs)
    (fixedWord_fast (fsBare_fast hw) (fast_const 0)) hi

theorem fsDirect_print (hw : Small g) : BinaryPrinted (fun q => fsDirect (g q)) := by
  have ht := hw.comp TMPair.unpair.fst
  have hz := fsBare_fast ht
  have hn := nplus hz (fast_const 2)
  refine ⟨nplus (fast_const 2) (fsFwdPrice_fast hw),?_,?_⟩
  · intro i hi
    exact concat_fast (fast_const 2) firstPair_fast
      (fsFwd_fast hn ht hz (wordAt_fast (fast_const 0) ht.binary)) hi
  · intro i hi
    exact fsOutPort_fast ht (fsFwdBank_fast hn ht hz (wordAt_fast (fast_const 0) ht.binary)) hi

theorem fsRetract_print (hw : Small g) : BinaryPrinted (fun q => fsRetract (g q)) := by
  have ht := hw.comp TMPair.unpair.fst
  have hz := fsBare_fast ht
  have hn := nplus hz (fast_const 2)
  refine ⟨nplus (fast_const 2) (fsInvPrice_fast hw),?_,?_⟩
  · intro i hi
    exact concat_fast (fast_const 2) firstPair_fast
      (fsInv_fast hn ht hz (wordAt_fast (fast_const 0) ht.binary)) hi
  · intro i hi
    exact fsOutPort_fast ht (fsInvBank_fast hn ht (wordAt_fast (fast_const 0) ht.binary)) hi

theorem fisherProductWidth_fast (hw : Small g) :
    Fast (fun q => fisherProductWidth (g q)) :=
  nplus (nplus (nplus (nplus (fsBare_fast hw) (fsBare_fast hw))
    (nplus (fast_const 2) (fsFwdPrice_fast hw))) (nplus (fast_const 2) (fsInvPrice_fast hw)))
      (fast_const 3)

theorem fisherProduct_small_print (hw : Small g) :
    Uniform parameters (fun q => fisherProductWidth (g q)) (fun q => fisherProduct (g q)) :=
  codec_print (fsBare_fast hw) (fsBare_fast hw) (fsDirect_print hw) (fsRetract_print hw)

theorem fisherProduct_print (hw : Fast g) :
    Uniform parameters (fun q => fisherProductWidth (g q)) (fun q => fisherProduct (g q)) :=
  uniform_unary (w:=fun _ => fisherProductWidth) (B:=fun _ => fisherProduct)
    hw (fun q => fisherProduct_lower (g q)) (fisherProduct_small_print unaryValue_small)

theorem fisherProduct_reverse_print (hw : Fast g) :
    Uniform parameters (fun q => fisherProductWidth (g q)) (fun q => dagger (fisherProduct (g q))) :=
  TMAdjoint.uniform_dagger (fisherProduct_print hw)

theorem fisherProduct_padded_bound (hn : 0<n) :
    (fisherProduct (bits n)).length ≤ 2000000*n*(bits n+1)^5 ∧
    fisherProductWidth (bits n) ≤ 2000000*n*(bits n+1)^5 := by
  have h : 2^bits n ≤ 2*n := by
    by_cases hn' : 1<n
    · have h' := Primitives.width_clog_lt n hn'
      rw [Primitives.width_pow] at h'
      exact h'.le
    · simp [bits,show n = 1 by omega]
  have hf : 1000000*2^bits n*(bits n+1)^5 ≤ 2000000*n*(bits n+1)^5 :=
    Nat.mul_le_mul_right _ (by omega)
  exact ⟨(fisherProduct_bound _).1.trans hf,(fisherProduct_bound _).2.trans hf⟩

end FourierSchur.SmallUniform

end
end

-- Pulse Slot Wire Fan Ready
section

/-! The actual width, precision and row-indexed supply used by the two-orientation query driver. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open GridPrinter.Request (key parse_key Input)
open OriginalAlphabet.PulseAddress.Bank
open Hot.Actual (pair_nat)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
variable {u : ℝ} {dual : Bool} {z : ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level Fan.Request.limit

open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate relocate_uniform)

def fanCircuit (hA : 0 ≤ A) (r : ℕ) (u : ℝ) (T : ℕ → ℕ)
    (V : fanMachine A r u T) (z : ℕ) :=
  output (U:=fanWork A r u T) hA r (fanRow A r u T V) z

def fanSize (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (z : ℕ) :=
  sizeAt (precision A r z) (sites z) (high z) (low z) (fun i => fanWork A r u T i z)

theorem fanSize_fast (A : ℝ) (r : ℕ) (u : ℝ) (ht : Fast T) : Fast (fanSize A r u T) :=
  size_fast (U:=fanWork A r u T) (precision_fast A r) sites_fast high_fast low_fast
    (fanWork_fast A r u ht)

theorem fanCircuit_uniform (hA : 0 ≤ A) {V : fanMachine A r u T} (ht : Fast T)
    (hv : ∀ dual, Generation.Uniform parameters _ (indexed (V dual))) :
    Generation.Uniform parameters (fanSize A r u T) (fanCircuit hA r u T V) ∧
    Generation.Uniform parameters (fanSize A r u T) (fun z => dagger (fanCircuit hA r u T V z)) :=
  output_uniform (U:=fanWork A r u T) hA r (fanRow A r u T V)
    (fanWork_fast A r u ht) (fun dual =>
      fanRow_uniform (V:=V) (dual:=dual) (hv dual))

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Sparse Cap Seed Time Reference
section

/-! Arbitrary external labels and many-to-one rounding. Two labels may have
identical clock words while carrying different real times. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model OriginalAlphabet OriginalAlphabet.Retained
open BitCircuit (code)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open scoped Classical Real
variable {k l s d p w K L : ℕ} {A C a x y : ℝ}

variable {I : Type*} {q n : ℕ}
open Restrict (act)

abbrev paddedInputs (q p w K s d : ℕ) :=
  Bits (2*q+4) → Restrict.Raw p w K s d

def retainedTimes (Y : I → Bits (2*q+4) → ℝ) (v : I → paddedInputs q p w K s d) : Prop :=
  ∀ i t, v i t ≠ 0 → |Y i t| ≤ (s:ℝ)/d ∧ paddedClock q s d (Y i t) = t

theorem times_supported (hs : 1 ≤ s) (hd : 1 ≤ d)
    {Y : I → Bits (2*q+4) → ℝ} {v : I → paddedInputs q p w K s d}
    (hy : retainedTimes Y v) (i : I) (t : Bits (2*q+4)) (h : v i t ≠ 0) :
    |Signed.duration q t| ≤ 1 := by
  obtain ⟨hm,he⟩ := hy i t h
  rw [← he]
  exact (paddedClock_error q hs hd hm).1

theorem timedDistance (A : ℝ) (dual : Bool) (hL : 240 ≤ L)
    (hs : 1 ≤ s) (hd : 1 ≤ d)
    (hS : (s:ℝ) ≤ Real.exp (C*L)) (hD : (d:ℝ) ≤ Real.exp (C*L))
    (hq : q = timePrecision L A C)
    (B : paddedInputs q p w K s d → Space n)
    (hb : ∀ v u, ‖B v - B u‖^2 = ∑ t, ‖v t-u t‖^2)
    (Y : Bits (2*q+4) → ℝ) (v : paddedInputs q p w K s d)
    (hy : ∀ t, v t ≠ 0 → |Y t| ≤ (s:ℝ)/d ∧ paddedClock q s d (Y t) = t) :
    ‖B (fun t => act dual (Signed.duration q t) (v t)) -
      B (fun t => paddedAction dual (Y t) (v t))‖ ≤
      Real.sqrt (∑ t, ‖v t‖^2) * Real.exp (-A*L) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hb,mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _)
    ((paddedAction_error A dual hL hs hd hS hD hq t (v t) (hy t)).trans ?_) 2
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) (norm_nonneg _)

theorem paddedReference (A : ℝ) (dual : Bool) (hL : 240 ≤ L)
    (hs : 1 ≤ s) (hd : 1 ≤ d)
    (hS : (s:ℝ) ≤ Real.exp (C*L)) (hD : (d:ℝ) ≤ Real.exp (C*L))
    (hq : q = timePrecision L (A+1) C)
    (B : paddedInputs q p w K s d → Space n) (G : Circuit n)
    (hb : ∀ v u, ‖B v - B u‖^2 = ∑ t, ‖v t-u t‖^2)
    (Y : I → Bits (2*q+4) → ℝ) (v : I → paddedInputs q p w K s d)
    (hy : retainedTimes Y v)
    (hn : HasSum (fun i => ∑ t, ‖v i t‖^2) 1)
    (he : ∀ i, (∀ t, v i t ≠ 0 → |Signed.duration q t| ≤ 1) →
      ‖run G (B (v i)) - B (fun t => act dual (Signed.duration q t) (v i t))‖ ≤
        Real.sqrt (∑ t, ‖v i t‖^2) * Real.exp (-(A+1)*L)) :
    let u := fun i t => paddedAction dual (Y i t) (v i t)
    let E := fun i => ‖run G (B (v i)) - B (u i)‖^2
    let F := fun i => ‖run (dagger G) (B (u i)) - B (v i)‖^2
    (Summable E ∧ Real.sqrt (∑' i, E i) ≤ Real.exp (-A*L)) ∧
      (Summable F ∧ Real.sqrt (∑' i, F i) ≤ Real.exp (-A*L)) := by
  intro u E F
  let b := fun i => Real.sqrt (∑ t, ‖v i t‖^2)
  have h : HasSum (fun i => b i ^ 2) 1 := by
    simp only [b,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact hn
  refine ActiveKeys.by_reference G (fun i => B (v i)) (fun i => B (u i)) b _
    (Real.exp_pos _).le h ?_
  intro i
  have hf := he i (times_supported hs hd hy i)
  have ht := timedDistance (A+1) dual hL hs hd hS hD hq B hb (Y i) (v i) (hy i)
  have hgood : ‖run G (B (v i)) - B (u i)‖ ≤ b i * Real.exp (-A*L) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (B (fun t => act dual (Signed.duration q t) (v i t))) _).trans ?_
    refine (add_le_add hf ht).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (rounding_charge hL A) (Real.sqrt_nonneg _)
  refine ⟨hgood,?_⟩
  rw [run_dagger,← (run G).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact hgood

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Sparse Cap Seed Time Input
section

/-! Any real label can be retained alongside the clock. The reference index
keeps distinct labels separate even when their low precision codes coincide. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model OriginalAlphabet OriginalAlphabet.Retained
open BitCircuit (code)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open scoped Classical Real
variable {k l s d p w K L : ℕ} {A C a x y : ℝ}

variable {I : Type*}

def labeledClock (q : ℕ) (Y : I → ℝ) (v : I → Restrict.Raw p w K s d) :
    I → paddedInputs q p w K s d :=
  fun i t => if t = paddedClock q s d (Y i) then v i else 0

theorem labeledClock_retained (q : ℕ) (Y : I → ℝ) (v : I → Restrict.Raw p w K s d)
    (hy : ∀ i, v i ≠ 0 → |Y i| ≤ (s:ℝ)/d) :
    retainedTimes (fun i _ => Y i) (labeledClock q Y v) := by
  intro i t h
  by_cases ht : t = paddedClock q s d (Y i)
  · rw [labeledClock,if_pos ht] at h
    exact ⟨hy i h,ht.symm⟩
  · exact False.elim (h (by rw [labeledClock,if_neg ht]))

theorem labeledClock_mass (q : ℕ) (Y : I → ℝ) (v : I → Restrict.Raw p w K s d)
    (hn : HasSum (fun i => ‖v i‖^2) 1) :
    HasSum (fun i => ∑ t, ‖labeledClock q Y v i t‖^2) 1 := by
  convert hn using 1
  funext i
  rw [Finset.sum_eq_single (paddedClock q s d (Y i))]
  · simp only [labeledClock,if_true]
  · intro t _ ht
    simp only [labeledClock,if_neg ht,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  · simp

theorem labeledClock_value (q : ℕ) (Y : I → ℝ) (v : I → Restrict.Raw p w K s d) (i : I) :
    labeledClock q Y v i (paddedClock q s d (Y i)) = v i := by
  simp only [labeledClock,if_true]

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Original Alphabet Active Keys Machine Accounting
section

/-! The marked and expanded gate costs use the same polynomial for the unmarked sublist. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

open PulseSlot.Variable (Sectors occupied)
variable {ι : Type*}

open PulseSlot.Variable.Restrict (Raw act)
open PulseSlot.Signed (duration)
open Retained (State evolution)

open PulseSlot.Variable.Physical.Vacua
open PulseSlot.Variable.Physical.Vacua.Print (memory registerRule volumeRule gateFee)
attribute [local irreducible] Nat.unpair
attribute [local irreducible] Fan.Request.input Fan.Request.limit Fan.Request.level
attribute [local irreducible] Rack.localBits Rack.groupBits Fan.Request.dim
variable {T : ℕ → ℕ} {Z₀ : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}

def Receipt {v r : ℕ} (U : Circuit v) (G : Circuit r)
    (K L n q b D₀ : ℕ) (Y F W : Polynomial ℕ) : Prop :=
  let D := trigger G
  let B := K * F.eval L
  (Trace D U n ∧ Trace (dagger D) (dagger U) n) ∧
  (PulseSlot.Visit.budget D 0 U n B ∧
    PulseSlot.Visit.budget (dagger D) 0 (dagger U) n B ∧
    PulseSlot.Visit.Paid (DigitalPulse.Edge.Echo.twin G) U n B) ∧
  n * b^2 ≤ K * (W * countRule countPower).eval L ∧
  D₀ * b ≤ max D₀ K * (radiusRule countPower).eval L ∧
  v ≤ K * ((2:Polynomial ℕ)*Y).eval L ∧
  n * q ≤ K * W.eval L ∧
  ∃ x ≤ B, U.length = x + n*D.length ∧ (dagger U).length = x+n*(dagger D).length

theorem joint_accounting {K L v m n r q : ℕ} {Y F W : Polynomial ℕ}
    {U : Circuit (v+m)} {G : Circuit r} {s b D₀ : ℕ}
    (hv : v + s + s ≤ K * Y.eval L) (hm : m ≤ v)
    (ht : n*q ≤ K * W.eval L)
    (hT : Trace (trigger G) U n ∧ Trace (dagger (trigger G)) (dagger U) n)
    (he : U.length ≤ K * F.eval L + n*(trigger G).length)
    (hR : n * b^2 ≤ K * (W * countRule countPower).eval L)
    (hS : D₀ * b ≤ max D₀ K * (radiusRule countPower).eval L) :
    Receipt U G K L n q b D₀ Y F W :=
  ⟨hT,trace_charged_le hT.1 he,hR,hS,machine_costs hv hm ht hT.1 he⟩

theorem machine_accounting (A C a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader A C a dual) (J : ℕ → ℕ) (z : ℕ)
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hk : (Fan.Request.input z).1 ≤ Fan.Request.limit z)
    (hl : (Fan.Request.input z).2.1 ≤ Fan.Request.limit z)
    (hR : RationalPair.library.constant ≤ Fan.Request.level z)
    (ht : 80*(a+1)+1 ≤ Fan.Request.level z)
    (hq : Tape.Runs A C a dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hb : ∀ c, 2 ≤ c → T c + (Z₀ c).length ≤ P.eval c) :
    let U := machine A C a dual ha₀ T Z₀ Q J z
    let K := Fan.Request.limit z
    let L := Fan.Request.level z
    let n := invocations A C a dual z
    let Y := Vacua.Print.topRule A C a dual + volumeRule * Vacua.Print.spaceFee (registerRule A a) +
      Vacua.Print.overhead A a P
    let F := 12*Y + Series.tariff A C a dual*(2*parityRule + Y +
      (2:Polynomial ℕ)*Commands.polynomial A C a dual + volumeRule * gateFee (registerRule A a))
    Receipt U (gates A a z) K L n ((2^localBits z)^2) (ClockLift.Request.capacity z)
      (Fan.Request.dim z) Y F (Series.totalPoly A C a dual) := by
  intro U K L n Y F
  let D := trigger (gates A a z)
  let B := K * F.eval L
  have hS := Vacua.stack A C a dual ha₀ hA ha z hk hl hL hd hD hK hb
  dsimp only at hS
  rw [dagger_cost] at hS
  let V := entrance A C a dual ha₀ T Z₀ z
  let w := Vacua.Print.extra A a T z
  have hv : widthPlus A C a dual (Vacua.Print.memory a) z w + V.length + V.length ≤
      K * Y.eval L := by
    unfold K L Y V w
    with_reducible exact hS
  have he : U.length ≤ B + n * D.length := by
    unfold U machine B F n D K L
    with_reducible exact (guarded_fee (Vacua.Print.memory a) Q z w (J z) V hA ha hL hd hD hK
      hk hl hR ht hq Y hv)
  with_reducible exact (joint_accounting (K:=K) (L:=L) (v:=allowance A C a dual T z)
    (m:=annotations A C z) (n:=n) (q:=(2^localBits z)^2) (Y:=Y) (F:=F)
    (W:=Series.totalPoly A C a dual) (U:=U) (G:=gates A a z) (s:=V.length) hv
    (annotations_le A C a dual (Vacua.Print.memory a) z w) (tensors A C a dual z hL hd)
    (machine_trace A C a dual ha₀ T Z₀ Q J z) he
    (machine_weight A C a dual z hL hd) (device_radius z))

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Machine Certificate
section

/-! One printer handles every dense input word, all reference systems and both directions. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

open PulseSlot.Variable (Sectors occupied)
variable {ι : Type*}

open PulseSlot.Variable.Restrict (Raw act)
open PulseSlot.Signed (duration)
open Retained (State evolution)

open PulseSlot.Variable.Physical.Vacua
open PulseSlot.Variable.Physical.Vacua.Print (memory registerRule volumeRule gateFee)
attribute [local irreducible] Nat.unpair
attribute [local irreducible] Fan.Request.input Fan.Request.limit Fan.Request.level
attribute [local irreducible] Rack.localBits Rack.groupBits Fan.Request.dim
variable {T : ℕ → ℕ} {Z₀ : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}

theorem machine_certificate (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hT : Fast T) (hZ : Uniform parameters _ Z₀)
    (hb : ∀ c, 2 ≤ c → T c + (Z₀ c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z₀ c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    let W := machineWidth A (precisionFactor a) a dual T
    ∃ (Q : Tape.Loader A (precisionFactor a) a dual),
      Uniform GridPrinter.Request.parameters _ Q ∧ Fast W ∧
      ∀ J : ℕ → ℕ, Fast J →
      let U := machine A (precisionFactor a) a dual ha₀ T Z₀ Q J
      Uniform parameters W U ∧ Uniform parameters W (fun z => dagger (U z)) ∧
      ∀ z, machineThreshold A a ≤ Fan.Request.level z → 1 ≤ Fan.Request.dim z →
      (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z) →
      (Fan.Request.limit z:ℝ) ≤ Real.exp (a*Fan.Request.level z) →
      (Fan.Request.input z).1 ≤ Fan.Request.limit z →
      (Fan.Request.input z).2.1 ≤ Fan.Request.limit z →
      2^Fan.Request.exponent z ≤ Fan.Request.limit z →
      ∀ hj : J z ≤ Fan.Request.dim z,
      let L := Fan.Request.level z
      (
       let U := machine A (precisionFactor a) a dual ha₀ T Z₀ Q J z
       let K := Fan.Request.limit z
       let L := Fan.Request.level z
       let n := invocations A (precisionFactor a) a dual z
       let Y := Vacua.Print.topRule A (precisionFactor a) a dual + volumeRule * Vacua.Print.spaceFee (registerRule A a) +
         Vacua.Print.overhead A a P
       let F := 12*Y + Series.tariff A (precisionFactor a) a dual*(2*parityRule + Y +
         (2:Polynomial ℕ)*Commands.polynomial A (precisionFactor a) a dual + volumeRule * gateFee (registerRule A a))
       Receipt U (gates A a z) K L n ((2^localBits z)^2) (ClockLift.Request.capacity z)
         (Fan.Request.dim z) Y F (Series.totalPoly A (precisionFactor a) a dual)) ∧
      ∀ (I : Type*) (x : I → Family A (precisionFactor a) z (J z)),
      HasSum (fun i => ∑ t, ‖x i t‖^2) 1 →
      (∀ i t, x i t ≠ 0 → |PulseSlot.Signed.duration
        (Timed.precision A (precisionFactor a) (Fan.Request.input z)) t| ≤ 1) →
      let B := assembly A a dual T z hj
      let y := fun i => evolveAll A (precisionFactor a) dual z (x i)
      let E := fun i => ‖run (U z) (B (x i)) - B (y i)‖^2
      let R := fun i => ‖run (dagger (U z)) (B (y i)) - B (x i)‖^2
      (Summable E ∧ Real.sqrt (∑' i, E i) ≤ Real.exp (-A*L)) ∧
        (Summable R ∧ Real.sqrt (∑' i, R i) ≤ Real.exp (-A*L)) := by
  intro W
  obtain ⟨Q,hq,hr⟩ := machine_supplier A (precisionFactor a) a dual
  refine ⟨Q,hq,?_,?_⟩
  · exact (machine_uniform ha₀ hT hZ hq (J:=id) fast_id).1
  intro J hj U
  have h := (machine_uniform ha₀ hT hZ hq hj).2
  refine ⟨h.1,h.2,?_⟩
  intro z hL hd hD hK hk hl hdense hj₀ L
  have hQ := hr z hL hd
  obtain ⟨hl₀,hl₁,hR,ht⟩ := machine_ready hL
  with_reducible refine ⟨machine_accounting A (precisionFactor a) a dual ha₀ Q J z hA ha hl₁ hd
    hD hK hk hl hR ht hQ hb,?_⟩
  intro I x hn ht₁
  with_reducible exact (machine_reference A a dual ha₀ Q J z hQ hz hA ha hl₀ hD hd
    hdense hj₀ x hn ht₁)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end
