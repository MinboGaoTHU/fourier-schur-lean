import FourierSchur.AlphabetCircuits.HotControl
import FourierSchur.CircuitPrimitives.SmallUniformBoost
import FourierSchur.AlphabetCircuits.Generators
import FourierSchur.CircuitPrimitives.PulseCompactPhysical
import FourierSchur.MainResults.TransformDefinitions

-- Small Uniform Block Address
section

/-! # Binary access to raw cells, including clipping the short final block and switching tableau -/
set_option autoImplicit false
set_option maxHeartbeats 210000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

open SmallValid (bits Raw RawPath side read)
open BitCircuit (width)

def board (a : Bool) (i : ℕ) := side a (ruleAt i)

theorem board_fast (a : Bool) : Fast (board a) := by
  have he (i : ℕ) : board a i =
      if i%7=0 then a else if i%7=2 then true else decide (4 < i%7) := by
    have h : i%7 < 7 := Nat.mod_lt _ (by decide)
    unfold board ruleAt
    generalize i%7 = j at h ⊢
    interval_cases j <;> rfl
  rw [funext he]
  have h := TMDiv.nat_mod.comp ((fast_id (α:=ℕ)).pair (fast_const 7))
  exact A2TM.choose (EffectiveLibraryBinary.nat_eq.comp (h.pair (fast_const 0))) (fast_const a)
    (A2TM.choose (EffectiveLibraryBinary.nat_eq.comp (h.pair (fast_const 2))) (fast_const true)
      (EffectiveLibraryBinary.nat_lt.comp ((fast_const 4).pair h)))

def cellNumber (k j l : ℕ) := min (min l (subRows k) + SmallValid.spanSize k * min j (subCols k)) (k-1)

theorem number_eq (hk : 0 < k) (j l : ℕ) :
    (blocksOf hk (item (subCols k) j) (item (subRows k) l)).val = cellNumber k j l := rfl

theorem cellNumber_fast {s j l : ℕ → ℕ} (hs : Fast s) (hj : Fast j) (hl : Fast l) :
    Fast (fun q => cellNumber (s q) (j q) (l q)) := by
  have hx := fast_two (f:=min) min_fast hl (subRows_fast.comp hs)
  have hy := fast_two (f:=min) min_fast hj (subCols_fast.comp hs)
  exact fast_two (f:=min) min_fast (nplus hx (nprod (span_fast.comp hs) hy))
    (fast_two (f:=Nat.sub) nat_sub hs (fast_const 1))

def rawStride (k : ℕ) := bits k + bits k
def boardPos (k : ℕ) (a : Bool) (l j : ℕ) :=
  if a then k * rawStride k + (j + rawStride k*l) else j + rawStride k*l

def rawCellBit (a : Bool) (l : Fin k) (j : Fin (rawStride k)) : Fin (labelBits k) :=
  if a then Fin.natAdd (k * rawStride k) (finProdFinEquiv (l,j))
  else Fin.castAdd (k * rawStride k) (finProdFinEquiv (l,j))

theorem rawCellBit_val (a : Bool) (l : Fin k) (j : Fin (rawStride k)) :
    (rawCellBit a l j).val = boardPos k a l.val j.val := by
  cases a <;> rfl

theorem rawCellBit_read (a : Bool) (l : Fin k) (j : Fin (rawStride k)) (z : Raw k) :
    BitCircuit.code (A:=Raw k) z (rawCellBit a l j) =
      BitCircuit.code ((read a z).data l) j := by
  rcases z with ⟨x,y⟩
  rw [LabelConversion.code_pair]
  have h (v : RawPath k) : BitCircuit.code v (finProdFinEquiv (l,j)) =
      BitCircuit.code (v.data l) j :=
    SchurCode.pack_bit (fun r => BitCircuit.code (v.data r)) l j
  cases a
  · exact (SchurCode.join_left (BitCircuit.code x) (BitCircuit.code y) _).trans (h x)
  · exact (SchurCode.join_right (BitCircuit.code x) (BitCircuit.code y) _).trans (h y)

theorem rawStride_fast : Fast rawStride := nplus index_fast index_fast

theorem boardPos_fast {s l j : ℕ → ℕ} {a : ℕ → Bool}
    (hs : Fast s) (ha : Fast a) (hl : Fast l) (hj : Fast j) :
    Fast (fun q => boardPos (s q) (a q) (l q) (j q)) := by
  have hw := rawStride_fast.comp hs
  have h := nplus hj (nprod hw hl)
  exact ha.branch (nplus (nprod hs hw) h) h

def blockPos (a : Bool) (k i j l b : ℕ) :=
  boardPos k (board a i) (cellNumber k j l) b

theorem blockPos_fast {s i j l b : ℕ → ℕ} (a : Bool)
    (hs : Fast s) (hi : Fast i) (hj : Fast j) (hl : Fast l) (hb : Fast b) :
    Fast (fun q => blockPos a (s q) (i q) (j q) (l q) (b q)) :=
  boardPos_fast hs ((board_fast a).comp hi) (cellNumber_fast hs hj hl) hb

theorem blockPos_read (hk : 0 < k) (a : Bool) (i j l : ℕ) (b : Fin (rawStride k)) (z : Raw k) :
    ∃ w : Fin (labelBits k), w.val = blockPos a k i j l b.val ∧
      BitCircuit.code (A:=Raw k) z w = BitCircuit.code
        ((read (side a (ruleAt i)) z).data (blocksOf hk (item (subCols k) j) (item (subRows k) l))) b :=
  ⟨rawCellBit (board a i) (blocksOf hk (item (subCols k) j) (item (subRows k) l)) b,
   rawCellBit_val _ _ _,rawCellBit_read _ _ _ z⟩

theorem testbit_two {s b : ℕ → ℕ} (hs : Fast s) (hb : Fast b) :
    Fast (fun q => (s q).testBit (b q)) := bit_fast.comp (hs.pair hb)

theorem stamp_fast {s j l b : ℕ → ℕ} (hs : Fast s) (hj : Fast j) (hl : Fast l) (hb : Fast b) :
    Fast (fun q => (cellNumber (s q) (j q) (l q)).testBit (b q)) :=
  testbit_two (cellNumber_fast hs hj hl) hb

theorem stamp_read (hk : 0 < k) (j l : ℕ)
    (b : Fin (width (SmallValid.Tag (bits k)))) :
    BitCircuit.code (SmallValid.stamp (blocksOf hk (item (subCols k) j) (item (subRows k) l))) b =
      (cellNumber k j l).testBit b.val :=
  SortedJoin.code_word _ _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Tap
section

/-! # Explicit, bounded physical realization of one NAND or constant instruction -/
set_option autoImplicit false
set_option maxHeartbeats 210000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

structure Tap (N : ℕ) where
  x : Fin N
  y : Fin N
  z : Fin N
  fixed : Bool
  mark : Bool
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

def tapGate (s : Tap N) : Circuit N :=
  let g := [bitNot s.z]
  if s.fixed then (if s.mark then g else g ++ g)
  else (if s.mark then [controlNot s.x s.z s.xz] else triple s.x s.y s.z s.xy s.xz s.yz) ++ g

def tapValue (s : Tap N) (v : Bits N) : Bool :=
  if s.fixed then s.mark else !(if s.mark then v s.x else (v s.x && v s.y))

theorem tap_length (s : Tap N) : 0 < (tapGate s).length ∧ (tapGate s).length ≤ 6 := by
  unfold tapGate
  dsimp only
  split_ifs <;> simp [triple]

theorem tap_run (s : Tap N) (v : Bits N) (h : v s.z = false) :
    run (tapGate s) (ket v) = ket (Function.update v s.z (tapValue s v)) := by
  unfold tapGate tapValue
  dsimp only
  cases hf : s.fixed <;> cases hm : s.mark <;> simp only [Bool.false_eq_true, if_true,if_false]
  · rw [run_append,triple_action,not_run,flipAt,Function.update_self,Function.update_idem,h,
      Bool.false_xor]
  · rw [run_append,controlledNot_run,not_run,flipAt,Function.update_self,Function.update_idem,h,
      Bool.false_xor]
  · rw [run_append,not_run,not_run,flipAt,flipAt,Function.update_self,Function.update_idem,h]
    rfl
  · rw [not_run,flipAt,h]
    rfl

def asTap (a : Wires n N) (d f g : Fin N) (h : ∀ i, a i ≠ d) (hf : ∀ i, a i ≠ g)
    (hfg : f ≠ g) (hfd : f ≠ d) (hgd : g ≠ d) (op : Op n) : Tap N :=
  match op with
  | .const b => ⟨f,g,d,true,b,hfg,hfd,hgd⟩
  | .nand i j =>
    if he : a i = a j then ⟨a i,g,d,false,true,hf i,h i,hgd⟩
    else ⟨a i,a j,d,false,false,he,h i,h j⟩

theorem asTap_run (a : Wires n N) (d f g : Fin N) (h : ∀ i, a i ≠ d) (hf : ∀ i, a i ≠ g)
    (hfg : f ≠ g) (hfd : f ≠ d) (hgd : g ≠ d) (op : Op n) (v : Bits N) (hv : v d = false) :
    run (tapGate (asTap a d f g h hf hfg hfd hgd op)) (ket v) =
      ket (Function.update v d (op.eval (v ∘ a))) := by
  have he : (asTap a d f g h hf hfg hfd hgd op).z = d := by
    cases op <;> simp only [asTap]
    split <;> rfl
  rw [tap_run _ v (he.symm ▸ hv),he]
  cases op with
  | const b => rfl
  | nand i j =>
    rw [asTap]
    split
    · rename_i ha
      simp only [Op.eval,Function.comp_apply,tapValue,ha,Bool.and_self]
      rfl
    · rfl

variable {w : ℕ → ℕ} {s : ∀ q, Tap (w q)}

def TapFast (s : ∀ q, Tap (w q)) :=
  Fast (fun q => (s q).x.val) ∧ Fast (fun q => (s q).y.val) ∧ Fast (fun q => (s q).z.val) ∧
  Fast (fun q => (s q).fixed) ∧ Fast (fun q => (s q).mark)

theorem uniform_tap (hw : Fast w) (hs : TapFast s) :
    Uniform parameters w (fun q => tapGate (s q)) := by
  obtain ⟨hx,hy,hz,hf,hm⟩ := hs
  have hn := uniform_not (i:=fun q => (s q).z) hw hz
  have hc := uniform_two (perm cx) (print_perm cx) hw hx hz (fun q => (s q).xz)
  have ht := uniform_triple hw hx hy hz (fun q => (s q).xy)
    (fun q => (s q).xz) (fun q => (s q).yz)
  have hp := uniform_branch hn (TMAdjoint.uniform_append hn hn) hm 2
    (fun _ => Nat.le_succ 1) (fun _ => le_rfl)
  have hu := uniform_branch hc ht hm 5 (fun _ => show 1 ≤ 5 by decide) (fun _ => le_rfl)
  refine uniform_branch hp (TMAdjoint.uniform_append hu hn) hf 6 ?_ ?_
  · intro q; split <;> simp
  · intro q; split <;> simp [triple]

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Basis Grid
section

/-! # The physical set change on the two words beside the coherent grid register -/
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.PulseGrid
open Model NandCompiler BitCircuit Finset BinaryQFT HaarLoops HaarDynamics
open Control (place flat split_pack place_run)
open scoped Classical Matrix
variable {k l g r b t n : ℕ}
open HaarPulse HaarTail Tableaux HighestWeight
attribute [local instance 9000] space_complete
set_option maxRecDepth 4500

open PulseCompact PulseCoordinate
variable {κ m : ℕ}

theorem active_sum (C : Circuit m) (w : Space (m+n)) (x : Bits m) (y : Bits n) :
    run (place (flat m n) C) w (Control.pack (flat m n) y x) =
      ∑ z, Generation.entry m (run C) x z * w (Control.pack (flat m n) y z) := by
  rw [← split_pack,place_run,BinaryQFT.run_at]
  rfl

theorem other_sum (C : Circuit n) (w : Space (m+n)) (x : Bits m) (y : Bits n) :
    run (beside m C) w (Control.pack (flat m n) y x) =
      ∑ z, Generation.entry n (run C) y z * w (Control.pack (flat m n) z x) := by
  rw [beside,← GridFlagAux.pack_turn,← split_pack,place_run,BinaryQFT.run_at]
  simp only [split_pack,GridFlagAux.pack_turn]

theorem beside_comm (C : Circuit m) (D : Circuit n) (w : Space (m+n)) :
    run (place (flat m n) C) (run (beside m D) w) =
      run (beside m D) (run (place (flat m n) C) w) := by
  apply PiLp.ext
  intro z
  obtain ⟨y,x,rfl⟩ := GridFlagAux.pack_surj (flat m n) z
  simp only [active_sum,other_sum,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem switch_comm (κ : ℕ) (ms : List (Axis g r)) (d e : Bool)
    (D : Circuit n) (w : Space (gridBits g r κ+n)) :
    run (switchCircuit κ n ms d e) (run (beside (gridBits g r κ) D) w) =
      run (beside (gridBits g r κ) D) (run (switchCircuit κ n ms d e) w) := by
  unfold switchCircuit forwardCircuit
  split_ifs
  · rfl
  · exact beside_comm _ _ _
  rw [run_dagger]
  apply (run (place (flat (gridBits g r κ) n) (gridSequence κ ms))).injective
  rw [LinearIsometryEquiv.apply_symm_apply,beside_comm,LinearIsometryEquiv.apply_symm_apply]

theorem beside_cells (C : Circuit n) (x : (Axis g r → ZMod (2^κ)) → Space n) :
    run (beside (gridBits g r κ) C) (allCells x) = allCells (fun z => run C (x z)) := by
  simp only [allCells,PulseCompact.join,TensorCall.controlled,one_smul,beside,map_sum,
    ShuffleLift.slot_run]

def changedCells (κ k l : ℕ) (p : Pulse g r) (undo : Bool) (x : Digital (2^κ) k l g r) :=
  allCells (κ:=κ) (fun z => jointData k l g r (wordAction k l p undo (x z)))

theorem run_changed (κ : ℕ) (hg : g = 2^b) (hr : r = 2^t) (dual : Bool)
    (q : PulseChoice) (undo : Bool) (x : Digital (2^κ) k l g r) :
    run (beside (gridBits g r κ) (wordChange k l hg hr q undo)) (digitalWires κ k l g r x) =
      changedCells κ k l (chosen r ⟨b,hg⟩ dual q) undo x := by
  change run _ (allCells (fun z => jointData k l g r (x z))) = _
  rw [beside_cells,changedCells]
  exact congrArg (allCells (κ:=κ) (g:=g) (r:=r)) (funext fun z => change_physical hg hr dual q undo (x z))

def basisStep (κ k l : ℕ) (hg : g = 2^b) (hr : r = 2^t) (q : PulseChoice)
    (ms : List (Axis g r)) (d e : Bool) :=
  beside (gridBits g r κ) (routeCircuit k l hg hr q) ++
    switchCircuit κ (pairBits k l g r) ms d e

theorem step_exact (hκ : 0 < κ) (hg : g = 2^b) (hr : r = 2^t) (dual : Bool)
    (q : PulseChoice) (ms : List (Axis g r)) (d e : Bool) (x : Digital (2^κ) k l g r) :
    run (basisStep κ k l hg hr q ms d e) (digitalWires κ k l g r x) =
      changedCells κ k l (chosen r ⟨b,hg⟩ dual q) false
        (switch (gridDFTList (2^κ) (States k l g r) ms) d e x) := by
  rw [basisStep,run_append,switch_comm,run_wires hκ]
  exact run_changed κ hg hr dual q false _

theorem step_length (κ k l : ℕ) (hg : g = 2^b) (hr : r = 2^t)
    (q : PulseChoice) (ms : List (Axis g r)) (d e : Bool) :
    (basisStep κ k l hg hr q ms d e).length ≤
      (if q.1 then l else k) * (if q.2.1 then b else 1) + ms.length * (κ^2+3*κ+2) := by
  rw [basisStep,append_cost,beside_length,route_length]
  exact Nat.add_le_add_left (switch_length _ _ _ _ _) _

end FourierSchur.PulseGrid

end
end

-- Small Uniform Transfers
section

/-! # Copy terminal wires to the strided output column in physical order -/
set_option autoImplicit false
set_option maxHeartbeats 210000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

structure Transfers (m N : ℕ) where
  src : Wires (m+1) N
  dst : Wires (m+1) N
  apart : Apart src dst
  distinct : Function.Injective dst

def transfer (B : Transfers m N) (j : ℕ) :=
  [controlNot (B.src (item m j)) (B.dst (item m j)) (B.apart _ _)]

def transferPrefix (B : Transfers m N) (r : ℕ) :=
  (List.range r).flatMap (transfer B)

def sendBits (B : Transfers m N) := transferPrefix B (m+1)

theorem transferPrefix_length (B : Transfers m N) (r : ℕ) : (transferPrefix B r).length = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [transferPrefix,List.range_succ,List.flatMap_append,List.flatMap_singleton,
      List.length_append,← transferPrefix,ih];rfl

theorem transferPrefix_run (B : Transfers m N) (s : Bits N) {r : ℕ} (hr : r ≤ m+1) :
    ∃ y, run (transferPrefix B r) (ket s) = ket y ∧
      (∀ i, i.val < r → y (B.dst i) = (s (B.dst i) ^^ s (B.src i))) ∧
      ∀ j, (∀ i, i.val < r → B.dst i ≠ j) → y j = s j := by
  induction r with
  | zero => exact ⟨s,rfl,fun i h => (Nat.not_lt_zero _ h).elim,fun j _ => rfl⟩
  | succ r ih =>
    obtain ⟨v,hv,ev,fv⟩ := ih (by omega)
    have hi : (item m r).val = r := min_eq_left (by omega)
    have hx := fv (B.src (item m r)) (fun i _ => (B.apart _ _).symm)
    have hy := fv (B.dst (item m r)) (fun i he => B.distinct.ne (fun h => by subst i;omega))
    rw [transferPrefix,List.range_succ,List.flatMap_append,List.flatMap_singleton,run_append,
      ← transferPrefix,hv,transfer,controlledNot_run,hy,hx]
    refine ⟨_,rfl,?_,?_⟩
    · intro i hi'
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hlt|he
      · rw [Function.update_of_ne (B.distinct.ne (show i ≠ item m r from fun e => by subst i;omega))]
        exact ev _ hlt
      · rw [show i = item m r from Fin.ext (he.trans hi.symm),Function.update_self]
    · intro j hj
      rw [Function.update_of_ne (hj (item m r) (by omega)).symm]
      exact fv _ (fun i he => hj i (by omega))

theorem sendBits_run (B : Transfers m N) (s : Bits N) :
    ∃ y, run (sendBits B) (ket s) = ket y ∧
      (∀ i, y (B.dst i) = (s (B.dst i) ^^ s (B.src i))) ∧ Frame B.dst s y := by
  obtain ⟨y,hy,ey,fy⟩ := transferPrefix_run B s le_rfl
  exact ⟨y,hy,fun i => ey i i.isLt,fun j hj => fy j (fun i _ => hj i)⟩

def TransferFast {w r : ℕ → ℕ} (B : ∀ q, Transfers (r q) (w q)) :=
  Fast (fun z : ℕ => ((B z.unpair.1).src (item (r z.unpair.1) z.unpair.2)).val) ∧
  Fast (fun z : ℕ => ((B z.unpair.1).dst (item (r z.unpair.1) z.unpair.2)).val)

theorem uniform_sendBits {w r : ℕ → ℕ} {B : ∀ q, Transfers (r q) (w q)}
    (hw : Fast w) (hr : Fast r) (hb : TransferFast B) :
    Uniform parameters w (fun q => sendBits (B q)) := by
  have h := uniform_two (perm cx) (print_perm cx) (hw.comp TMPair.unpair.fst)
    (i:=fun z => (B z.unpair.1).src (item (r z.unpair.1) z.unpair.2))
    (j:=fun z => (B z.unpair.1).dst (item (r z.unpair.1) z.unpair.2))
    hb.1 hb.2 (fun z => (B z.unpair.1).apart _ _)
  exact uniform_range (fun q => transfer (B q)) hw (succ_fast.comp hr)
    (fun q => (transferPrefix_length (B q) (r q+1)).ge) h

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Basis Schedule
section

/-! # Lines 1 and 7 of Algorithm 7.2 on the physical pulse prefix
The set and coordinate changes use exactly the original paired word
encoding, and their inverse runs the adjoint of the same gate list.
-/
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.PulseGrid
open Model NandCompiler BitCircuit Finset BinaryQFT HaarLoops HaarDynamics
open Control (place flat split_pack place_run)
open scoped Classical Matrix
variable {k l g r b t n : ℕ}
open HaarPulse HaarTail Tableaux HighestWeight
attribute [local instance 9000] space_complete
set_option maxRecDepth 4500

open PulseCompact PulseCoordinate FockUnitary HaarQuadrature HaarFinalParam
open scoped Real
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K L D c h κ : ℕ} {a A : ℝ}

def inBasisCells (κ k l : ℕ) (p : Pulse g r) (v : HaarPulse.Pulse.W k l g r) :=
  changedCells κ k l p false (encodeBasis (2^κ) k l g r p.momentum v)

def physicalStep (κ k l : ℕ) (hg : g = 2^b) (hr : r = 2^t) (q : PulseChoice) (d : Bool) :=
  basisStep κ k l hg hr q (univ : Finset (Axis g r)).toList d q.2.2.1

theorem adjoint_error (C : Circuit n) (x y : Space n) :
    ‖run (dagger C) y - x‖ = ‖run C x - y‖ := by
  rw [run_dagger,← (run C).norm_map ((run C).symm y - x),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]

theorem step_error (hκ : 0 < κ) (hg : g = 2^b) (hr : r = 2^t) (dual : Bool)
    (q : PulseChoice) (d : Bool) (v : HaarPulse.Pulse.W k l g r) :
    ‖run (physicalStep κ k l hg hr q d) (initialGrid κ k l g r d v) -
        inBasisCells κ k l (chosen r ⟨b,hg⟩ dual q) v‖ =
      ‖changeDefect (k:=k) (l:=l) (2^κ) (univ : Finset (Axis g r)).toList d q.2.2.1 v‖ := by
  have hy : inBasisCells κ k l (chosen r ⟨b,hg⟩ dual q) v =
      run (beside (gridBits g r κ) (routeCircuit k l hg hr q)) (initialGrid κ k l g r q.2.2.1 v) :=
    (run_changed κ hg hr dual q false (encodeBasis (2^κ) k l g r q.2.2.1 v)).symm
  rw [physicalStep,basisStep,run_append,switch_comm,hy,← map_sub,LinearIsometryEquiv.norm_map]
  exact circuit_defect hκ _ _ _ v

theorem step_reference {I : Type*}
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |time i| ≤ duration L c)
    (q : PulseChoice) (d : Bool) (hA : 0 < A) :
    let κ := 2*clockDepth a A L c
    let op := chosen r (chosen_count hg) dual
    let v := fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) time h
    let C := physicalStep κ k l (b:=bits L c D - Moments.groupBits K (bits L c D))
      (t:=Moments.groupBits K (bits L c D)) hg hr q d
    let X := fun i z => initialGrid κ k l g r d (v i z)
    let Y := fun i z => inBasisCells κ k l (op q) (v i z)
    let e := fun i => ∑ z, ‖run C (X i z) - Y i z‖^2
    let f := fun i => ∑ z, ‖run (dagger C) (Y i z) - X i z‖^2
    (Summable e ∧ √(∑' i, e i) ≤ Real.exp (-(A*L))) ∧
      (Summable f ∧ √(∑' i, f i) ≤ Real.exp (-(A*L))) := by
  have hκ : 0 < 2*clockDepth a A L c := by
    have := (clock_bounds hL ha hA).1
    omega
  have hp := step_error (k:=k) (l:=l) (g:=g) (r:=r)
      (b:=bits L c D - Moments.groupBits K (bits L c D)) (t:=Moments.groupBits K (bits L c D))
      hκ hg hr dual q d
  have he := (common_precision (k:=k) (l:=l) (h:=h) hg hr dual dist x p time
      hL ha hD hh hk hk' hx ht d q.2.2.1 hA).1
  simp only [adjoint_error,hp]
  exact ⟨he,he⟩

theorem dense_step_price (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hd : 2^bits L c D ≤ K)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hA : 0 < A) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hk : k ≤ K) (hl : l ≤ K) (q : PulseChoice) (d : Bool) :
    let κ := 2*clockDepth a A L c
    let C := physicalStep κ k l (b:=bits L c D - Moments.groupBits K (bits L c D))
      (t:=Moments.groupBits K (bits L c D)) hg hr q d
    ((C.length + (dagger C).length : ℕ):ℝ) ≤
      2*K*clockFactor a A c*L + 64*K*(clockFactor a A c)^2*(L:ℝ)^2 := by
  intro κ C
  let R := routeCircuit k l (b:=bits L c D - Moments.groupBits K (bits L c D))
    (t:=Moments.groupBits K (bits L c D)) hg hr q
  let F := switchCircuit κ (pairBits k l g r) (univ : Finset (Axis g r)).toList d q.2.2.1
  have hw : C.length = R.length + F.length := by
    change (beside (gridBits g r κ) R ++ F).length = _
    rw [append_cost,beside_length]
  have h₁ : ((R.length + (dagger R).length : ℕ):ℝ) ≤ 2*K*clockFactor a A c*L :=
    physical_price hg hr hL ha hA hD hk hl q
  have h₂ : (F.length:ℝ) ≤ 32*K*(clockFactor a A c)^2*(L:ℝ)^2 :=
    dense_price hg hr hd hL ha hA _ _ _
  rw [dagger_cost,hw]
  rw [dagger_cost] at h₁
  push_cast at h₁ ⊢
  linarith

end FourierSchur.PulseGrid

end
end

-- Small Uniform Trace Plan
section

/-! # Forward instructions, terminal XOR and the reverse pass as a single uniform circuit -/
set_option autoImplicit false
set_option maxHeartbeats 210000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

structure TracePlan (m N : ℕ) where
  cmds : List (Tap N)
  send : Transfers m N

def ahead (c : List (Tap N)) := c.flatMap tapGate
def emitPlan (r : TracePlan m N) := ahead r.cmds ++ sendBits r.send ++ dagger (ahead r.cmds)

theorem ahead_cost (c : List (Tap N)) : c.length ≤ (ahead c).length ∧
    (ahead c).length ≤ 6*c.length := by
  induction c with
  | nil => simp [ahead]
  | cons s c ih =>
    rw [ahead,List.flatMap_cons,List.length_append,← ahead,List.length_cons]
    have := tap_length s
    omega

theorem emitPlan_cost (r : TracePlan m N) :
    m+1 ≤ (emitPlan r).length ∧ (emitPlan r).length ≤ 12*r.cmds.length+(m+1) := by
  rw [emitPlan,List.length_append,List.length_append,dagger_cost,sendBits,transferPrefix_length]
  have := ahead_cost r.cmds; omega

def idleTap (h : 3 ≤ N) : Tap N :=
  ⟨⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,true,false,
    fun e => by have : 0 = (1:ℕ) := congrArg Fin.val e;omega,
    fun e => by have : 0 = (2:ℕ) := congrArg Fin.val e;omega,
    fun e => by have : 1 = (2:ℕ) := congrArg Fin.val e;omega⟩

def tapAt (h : 3 ≤ N) (c : List (Tap N)) (i : ℕ) := c.getD i (idleTap h)

theorem ahead_enum (h : 3 ≤ N) (c : List (Tap N)) :
    (List.range c.length).flatMap (fun i => tapGate (tapAt h c i)) = ahead c := by
  rw [← List.flatMap_map (tapAt h c) tapGate]
  have he : (List.range c.length).map (tapAt h c) = c := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    rw [List.getElem_map,List.getElem_range,tapAt,List.getD_eq_getElem _ _ hi']
  rw [he,ahead]

variable {w v : ℕ → ℕ} {r : ∀ q, TracePlan (v q) (w q)}

def PlanFast (h : ∀ q, 3 ≤ w q) (r : ∀ q, TracePlan (v q) (w q)) :=
  Fast (fun q => (r q).cmds.length) ∧
  TapFast (w:=fun z => w z.unpair.1) (fun z =>
    tapAt (h z.unpair.1) (r z.unpair.1).cmds z.unpair.2) ∧
  TransferFast (fun q => (r q).send)

theorem uniform_emitPlan (hw : Fast w) (hv : Fast v) (h : ∀ q, 3 ≤ w q) (hr : PlanFast h r) :
    Uniform parameters w (fun q => emitPlan (r q)) := by
  have ha : Uniform parameters w (fun q => ahead (r q).cmds) := by
    let A := fun q i => tapGate (tapAt (h q) (r q).cmds i)
    have he : rows A (fun q => (r q).cmds.length) = fun q => ahead (r q).cmds :=
      funext fun q => ahead_enum (h q) _
    rw [← he]
    apply uniform_range A hw hr.1 _ (uniform_tap (hw.comp TMPair.unpair.fst) hr.2.1)
    rw [he]
    exact fun q => (ahead_cost _).1
  exact TMAdjoint.uniform_append
    (TMAdjoint.uniform_append ha (uniform_sendBits hw hv hr.2.2)) (TMAdjoint.uniform_dagger ha)

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Chain Norm
section

/-! # Coherent errors with an arbitrary reference and a retained finite seed

We only need square summability of the differences. The separate ideal
and simulated columns need not satisfy auxiliary normalization promises.
-/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.PulseGrid
open Model Finset
open scoped Classical Real
variable {I α E : Type*} {n N : ℕ} {ε δ σ : ℝ}

variable [NormedAddCommGroup E]

abbrev CoherentBound (f : I → Fin n → E) (ε : ℝ) : Prop :=
  (Summable fun i => ∑ z, ‖f i z‖^2) ∧ √(∑' i, ∑ z, ‖f i z‖^2) ≤ ε

theorem coherent_mono {f g : I → Fin n → E} (h : CoherentBound f ε)
    (hle : ∀ i z, ‖g i z‖ ≤ ‖f i z‖) (he : ε ≤ δ) : CoherentBound g δ := by
  have hp (i : I) : ∑ z, ‖g i z‖^2 ≤ ∑ z, ‖f i z‖^2 :=
    sum_le_sum fun z _ => pow_le_pow_left₀ (norm_nonneg _) (hle i z) _
  have hs := Summable.of_nonneg_of_le (fun _ => sum_nonneg fun _ _ => sq_nonneg _) hp h.1
  exact ⟨hs,(Real.sqrt_le_sqrt (hs.tsum_le_tsum hp h.1)).trans (h.2.trans he)⟩

theorem coherent_part {f : I → Fin n → E} (h : CoherentBound f ε) (s : Finset I) :
    √(∑ p ∈ s ×ˢ (univ : Finset (Fin n)), ‖f p.1 p.2‖^2) ≤ ε := by
  rw [sum_product]
  exact (Real.sqrt_le_sqrt (h.1.sum_le_tsum s
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))).trans h.2

theorem finite_square_add (s : Finset I) (f g : I → E)
    (hf : √(∑ i ∈ s, ‖f i‖^2) ≤ ε) (hg : √(∑ i ∈ s, ‖g i‖^2) ≤ δ) :
    ∑ i ∈ s, ‖f i + g i‖^2 ≤ (ε+δ)^2 := by
  obtain ⟨he,he'⟩ := Real.sqrt_le_iff.mp hf
  obtain ⟨hd,hd'⟩ := Real.sqrt_le_iff.mp hg
  have hfg : ∑ i ∈ s, ‖f i‖ * ‖g i‖ ≤ ε*δ :=
    (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖f i‖) (fun i => ‖g i‖)).trans
      (mul_le_mul hf hg (Real.sqrt_nonneg _) he)
  calc
    _ ≤ ∑ i ∈ s, (‖f i‖^2 + 2*(‖f i‖*‖g i‖) + ‖g i‖^2) := by
      apply sum_le_sum
      intro i _
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f i) (g i)) 2).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum]
      nlinarith

theorem coherent_add {f g : I → Fin n → E} (hf : CoherentBound f ε) (hg : CoherentBound g δ) :
    CoherentBound (fun i z => f i z + g i z) (ε+δ) := by
  have hn : 0 ≤ fun i => ∑ z, ‖f i z + g i z‖^2 :=
    fun _ => sum_nonneg fun _ _ => sq_nonneg _
  have hp (s : Finset I) : ∑ i ∈ s, ∑ z, ‖f i z + g i z‖^2 ≤ (ε+δ)^2 := by
    have h := finite_square_add (s ×ˢ (univ : Finset (Fin n)))
      (fun p => f p.1 p.2) (fun p => g p.1 p.2) (coherent_part hf s) (coherent_part hg s)
    rwa [sum_product] at h
  exact ⟨summable_of_sum_le hn hp,Real.sqrt_le_iff.mpr
    ⟨add_nonneg ((Real.sqrt_nonneg _).trans hf.2) ((Real.sqrt_nonneg _).trans hg.2),
      Real.tsum_le_of_sum_le hn hp⟩⟩

theorem coherent_triangle {x y z : I → Fin n → E}
    (h₁ : CoherentBound (fun i j => x i j - y i j) ε)
    (h₂ : CoherentBound (fun i j => y i j - z i j) δ) :
    CoherentBound (fun i j => x i j - z i j) (ε+δ) := by
  simpa only [sub_add_sub_cancel] using coherent_add h₁ h₂

theorem coherent_zero (I : Type*) (n : ℕ) (E : Type*) [NormedAddCommGroup E] :
    CoherentBound (fun (_ : I) (_ : Fin n) => (0:E)) 0 := by
  simp [CoherentBound]

end FourierSchur.PulseGrid

end
end

-- Small Uniform Bank Map
section

/-! # Compile a NAND program to physical instructions on a prescribed bank and output column -/
set_option autoImplicit false
set_option maxHeartbeats 210000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

structure BankMap (n m t N : ℕ) where
  input : Wires n N
  target : Wires (m+1) N
  temp : Wires t N
  extra : Fin N
  it : Apart input target
  iw : Apart input temp
  tw : Apart target temp
  te : extra ≠ target 0
  we : ∀ j, extra ≠ temp j
  ti : Function.Injective target
  wi : Function.Injective temp

def advance (e : BankMap n m (t+1) N) : BankMap (n+1) m t N := {
  input := Fin.cons (e.temp 0) e.input
  target := e.target
  temp := e.temp ∘ Fin.succ
  extra := e.extra
  it := by
    intro i j
    cases i using Fin.cases with
    | zero => exact (e.tw j 0).symm
    | succ i => simpa using e.it i j
  iw := by
    intro i j
    cases i using Fin.cases with
    | zero => exact e.wi.ne (Fin.succ_ne_zero j).symm
    | succ i => simpa using e.iw i j.succ
  tw := fun i j => e.tw i j.succ
  te := e.te
  we := fun j => e.we j.succ
  ti := e.ti
  wi := e.wi.comp (Fin.succ_injective _) }

def bankTap (e : BankMap n m (t+1) N) (op : Op n) :=
  asTap e.input (e.temp 0) e.extra (e.target 0) (fun i => e.iw i 0) (fun i => e.it i 0)
    e.te (e.we 0) (e.tw 0 0) op

theorem bankTap_run (e : BankMap n m (t+1) N) (op : Op n) (v : Bits N)
    (hv : v (e.temp 0) = false) :
    run (tapGate (bankTap e op)) (ket v) =
      ket (Function.update v (e.temp 0) (op.eval (v ∘ e.input))) :=
  asTap_run _ _ _ _ _ _ _ _ _ op v hv

def addTap (s : Tap N) (r : TracePlan m N) : TracePlan m N :=
  ⟨s :: r.cmds,r.send⟩

def traceOf : {n t : ℕ} → Program n (m+1) t → BankMap n m t N → TracePlan m N
  | _, _, .outputs f, e =>
    ⟨[],e.input ∘ f,e.target,fun i j => e.it (f i) j,e.ti⟩
  | _, _, .step op p, e => addTap (bankTap e op) (traceOf p (advance e))

theorem traceOf_count (p : Program n (m+1) t) (e : BankMap n m t N) :
    (traceOf p e).cmds.length = t := by
  induction t generalizing n with
  | zero => cases p;rfl
  | succ t ih =>
    cases p with
    | step op p => rw [traceOf,addTap]; exact congrArg Nat.succ (ih p (advance e))

theorem traceOf_dst (p : Program n (m+1) t) (e : BankMap n m t N) :
    (traceOf p e).send.dst = e.target := by
  induction t generalizing n with
  | zero => cases p;rfl
  | succ t ih =>
    cases p with
    | step op p => exact ih p (advance e)

theorem addTap_emit (s : Tap N) (r : TracePlan m N) :
    emitPlan (addTap s r) = tapGate s ++ emitPlan r ++ dagger (tapGate s) := by
  simp only [emitPlan,addTap,ahead,List.flatMap_cons,dagger,List.reverse_append,
    List.map_append,List.append_assoc]

theorem traceOf_run (p : Program n (m+1) t) (e : BankMap n m t N) :
    XorSpec p.eval e.input e.target e.temp (emitPlan (traceOf p e)) := by
  induction t generalizing n with
  | zero =>
    cases p with
    | outputs f =>
      intro v _
      have he : emitPlan (traceOf (.outputs f) e) = sendBits (traceOf (.outputs f) e).send := by
        simp [emitPlan,traceOf,ahead,dagger]
      rw [he]
      exact sendBits_run (traceOf (.outputs f) e).send v
  | succ t ih =>
    cases p with
    | step op p =>
      intro s hs
      let z := Function.update s (e.temp 0) (op.eval (s ∘ e.input))
      have hz : ZeroOn (advance e).temp z := by
        intro i
        exact (Function.update_of_ne (e.wi.ne (Fin.succ_ne_zero i)) _ _).trans (hs i.succ)
      have hzin : z ∘ (advance e).input = Fin.cons (op.eval (s ∘ e.input)) (s ∘ e.input) := by
        funext i
        cases i using Fin.cases with
        | zero => simp [z, advance]
        | succ i => simp [z, advance, e.iw i 0]
      obtain ⟨y,ey,hy,fy⟩ := ih p (advance e) z hz
      change Frame e.target z y at fy
      let r := Function.update y (e.temp 0) false
      have hr : r ∘ e.input = s ∘ e.input := by
        funext i
        simp only [Function.comp_apply,r,Function.update_of_ne (e.iw i 0),
          fy (e.input i) (e.it.symm · i),z]
      have hrestore : run (tapGate (bankTap e op)) (ket r) = ket y := by
        rw [bankTap_run _ _ r (Function.update_self _ _ _),hr]
        have hy₀ : y (e.temp 0) = op.eval (s ∘ e.input) :=
          (fy (e.temp 0) (e.tw · 0)).trans (Function.update_self _ _ _)
        unfold r
        rw [Function.update_idem,← hy₀,Function.update_eq_self]
      refine ⟨r,?_,?_,?_⟩
      · rw [traceOf,addTap_emit,run_append,run_append,bankTap_run e op s (hs 0),ey,
          run_dagger,← hrestore,LinearIsometryEquiv.symm_apply_apply]
      · intro i
        have hh := hy i
        rw [hzin] at hh
        change y (e.target i) = (z (e.target i) ^^ _) at hh
        rw [show r (e.target i) = y (e.target i) from Function.update_of_ne (e.tw i 0) _ _,hh,
          show z (e.target i) = s (e.target i) from Function.update_of_ne (e.tw i 0) _ _]
        rfl
      · intro k hk
        by_cases he : k = e.temp 0
        · subst k
          exact (Function.update_self _ _ _).trans (hs 0).symm
        · simp only [r,Function.update_of_ne he,fy k hk,z]

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Chain
section

/-! # Physical sequences in the order of HaarTail.groupProduct

An entry at the head acts after all entries in the tail. Thus the
gate list for a tail is appended on the left of the current block.
-/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.PulseGrid
open Model Finset
open scoped Classical Real
variable {I α E : Type*} {n N : ℕ} {ε δ σ : ℝ}

abbrev CircuitBound (C : Circuit N) (x y : I → Fin n → Space N) (ε : ℝ) : Prop :=
  CoherentBound (fun i z => run C (x i z) - y i z) ε

theorem circuit_append {C D : Circuit N} {x y w : I → Fin n → Space N}
    (hC : CircuitBound C x y ε) (hD : CircuitBound D y w δ) :
    CircuitBound (C ++ D) x w (ε+δ) := by
  have h : CoherentBound (fun i z => run D (run C (x i z)) - run D (y i z)) ε := by
    simpa only [CoherentBound,← map_sub,LinearIsometryEquiv.norm_map] using
      (show CoherentBound (fun i z => run C (x i z) - y i z) ε from hC)
  simp only [CircuitBound,run_append]
  exact coherent_triangle (x:=fun i z => run D (run C (x i z))) (y:=fun i z => run D (y i z))
    (z:=w) h hD

theorem circuit_idle (x : I → Fin n → Space N) : CircuitBound [] x x 0 := by
  change CoherentBound (fun i z => x i z - x i z) _
  simp only [sub_self]
  exact coherent_zero I n (Space N)

theorem circuit_weaken {C : Circuit N} {x y : I → Fin n → Space N}
    (h : CircuitBound C x y ε) (he : ε ≤ δ) : CircuitBound C x y δ := ⟨h.1,h.2.trans he⟩

theorem circuit_reverse {C : Circuit N} {x y : I → Fin n → Space N}
    (h : CircuitBound C x y ε) : CircuitBound (dagger C) y x ε := by
  simpa only [CircuitBound,CoherentBound,adjoint_error] using h

def chain (U : α → Circuit N) : List α → Circuit N
  | [] => []
  | j :: as => chain U as ++ U j

theorem chain_length (U : α → Circuit N) (a : List α) :
    (chain U a).length = (a.map fun j => (U j).length).sum := by
  induction a with
  | nil => rfl
  | cons j as ih =>
    rw [chain,append_cost,ih,List.map_cons,List.sum_cons,add_comm]

theorem chain_cost (U : α → Circuit N) (a : List α) {maxPrice : ℕ}
    (h : ∀ j, (U j).length ≤ maxPrice) :
    (chain U a).length ≤ a.length * maxPrice := by
  induction a with
  | nil => simp [chain]
  | cons j as ih =>
    rw [chain,append_cost,List.length_cons,add_mul,one_mul]
    exact Nat.add_le_add ih (h j)

theorem chain_price (U : α → Circuit N) (a : List α) {maxPrice : ℝ}
    (h : ∀ j, ((U j).length:ℝ) ≤ maxPrice) :
    ((chain U a).length:ℝ) ≤ (a.length:ℝ) * maxPrice := by
  induction a with
  | nil => simp [chain]
  | cons j as ih =>
    rw [chain,append_cost,List.length_cons,Nat.cast_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add ih (h j)

theorem chain_weighted (U : α → Circuit N) (a : List α)
    (v : List α → I → Fin n → Space N) (err : α → ℝ)
    (h : ∀ (as : List α) (j : α), CircuitBound (U j) (v as) (v (j::as)) (err j)) :
    CircuitBound (chain U a) (v []) (v a) (a.map err).sum := by
  induction a with
  | nil => exact circuit_idle _
  | cons j as ih =>
    rw [chain,List.map_cons,List.sum_cons,add_comm]
    exact circuit_append ih (h as j)

theorem chain_error (U : α → Circuit N) (a : List α)
    (v : List α → I → Fin n → Space N)
    (h : ∀ (as : List α) (j : α), CircuitBound (U j) (v as) (v (j::as)) ε) :
    CircuitBound (chain U a) (v []) (v a) ((a.length:ℝ) * ε) := by
  induction a with
  | nil => simpa only [List.length_nil,Nat.cast_zero,zero_mul,chain] using circuit_idle (v [])
  | cons j as ih =>
    rw [chain,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact circuit_append ih (h as j)

theorem chain_reference (U : α → Circuit N) (a : List α)
    (v : List α → I → Fin n → Space N) {maxPrice : ℝ}
    (hc : ∀ j, ((U j).length:ℝ) ≤ maxPrice)
    (h : ∀ (as : List α) (j : α),
      let e := fun i => ∑ z, ‖run (U j) (v as i z) - v (j::as) i z‖^2
      Summable e ∧ √(∑' i, e i) ≤ ε) :
    let e := fun i => ∑ z, ‖run (chain U a) (v [] i z) - v a i z‖^2
    ((chain U a).length:ℝ) ≤ a.length * maxPrice ∧ Summable e ∧ √(∑' i, e i) ≤ a.length * ε :=
  ⟨chain_price U a hc,chain_error U a v h⟩

end FourierSchur.PulseGrid

end
end

-- Small Uniform Slots
section

/-! # Fixed-size NAND schedules with outputs numbered by cell index, independent of the encoding equivalence -/
set_option autoImplicit false
set_option maxHeartbeats 210000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

open BitCircuit (width code)
open SmallValid (Chunks Raw flagPrice)

def chooseBits (f : Fin k → Fin m) : {n t : ℕ} → Program n m t → Program n k t
  | _, _, .outputs b => .outputs (b ∘ f)
  | _, _, .step op p => .step op (chooseBits f p)

theorem chooseBits_eval (f : Fin k → Fin m) (p : Program n m t) (x : Bits n) :
    (chooseBits f p).eval x = p.eval x ∘ f := by
  induction t generalizing n with
  | zero => cases p; rfl
  | succ t ih =>
    cases p with
    | step op p => exact ih p (Fin.cons (op.eval x) x)

theorem exact_nodes (p : Program n m t) (ht : t ≤ u) :
    ∃ q : Program n m u, ∀ x, q.eval x = p.eval x := by
  induction ht with
  | refl => exact ⟨p,fun _ => rfl⟩
  | step _ ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨.step (.const false) (FanInTwo.rewire Fin.succ q),fun x => ?_⟩
    rw [Program.eval,FanInTwo.rewire_eval,hq]
    apply congrArg p.eval
    funext i
    simp

theorem boolean_nodes {A : Type} [BitCircuit.Encoding A] {f : A → Fin (m+1) → Bool}
    (h : BitCircuit.HasCost f t) :
    ∃ p : Program (width A) (m+1) (16*t), ∀ x, p.eval (code x) = f x := by
  obtain ⟨s,hs,P,hP⟩ := h
  obtain ⟨u,hu,Q,hQ⟩ := FanInTwo.lower P
  let o (j : Fin (m+1)) := BitCircuit.loc (Fin (m+1)) (width Bool) (j,0)
  obtain ⟨p,hp⟩ := exact_nodes (chooseBits o Q) (show u ≤ 16*t by omega)
  refine ⟨p,fun x => ?_⟩
  rw [hp,chooseBits_eval,hQ,hP]
  exact funext fun i => BitCircuit.code_loc (f x) i 0

def pairNodes (k m : ℕ) := 16*flagPrice k (m+1)
abbrev ReplyProgram (k m : ℕ) := Program (labelBits k) (m+1) (pairNodes k m)
def SlotRule (c : Chunks k (n+1) (m+1)) (i : ℕ) (j : Fin (n+1)) (p : ReplyProgram k m) :=
  ∀ z : Raw k, p.eval (BitCircuit.code (A:=Raw k) z) = responsesAt c i z j

theorem slot_exists (c : Chunks k (n+1) (m+1)) (hm : m+1 ≤ k) (i : ℕ) (j : Fin (n+1)) :
    ∃ p, SlotRule c i j p := by
  have h : BitCircuit.HasCost (fun z : Raw k => responsesAt c i z j)
      (flagPrice k (m+1)) :=
    SmallValid.flag_cost c (SmallValid.read_cost _ _) (SmallValid.read_cost _ _)
      (Nat.succ_pos m) hm (SmallValid.mode (ruleAt i)) (chunkAt n i) j
  exact boolean_nodes h

theorem pairNodes_fast {s v : ℕ → ℕ} (hs : Fast s) (hv : Fast v) :
    Fast (fun q => pairNodes (s q) (v q)) :=
  nprod (fast_const 16) (flag_fast hs (succ_fast.comp hv))

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Chain Ends
section

/-! # Pre- and post-processing around an ordered physical group sequence -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.PulseGrid
open Model Finset
open scoped Classical Real
variable {I α E : Type*} {n N : ℕ} {ε δ σ : ℝ}

def surround (B : Circuit N) (U : α → Circuit N) (a : List α) (D : Circuit N) :=
  B ++ chain U a ++ D

theorem surround_cost (B : Circuit N) (U : α → Circuit N) (a : List α) (D : Circuit N)
    {maxPrice : ℕ} (hc : ∀ j, (U j).length ≤ maxPrice) :
    (surround B U a D).length ≤ B.length + a.length * maxPrice + D.length := by
  rw [surround,append_cost,append_cost]
  exact Nat.add_le_add_right (Nat.add_le_add_left (chain_cost U a hc) _) _

theorem surround_price (B : Circuit N) (U : α → Circuit N) (a : List α) (D : Circuit N)
    {maxPrice : ℝ} (hc : ∀ j, ((U j).length:ℝ) ≤ maxPrice) :
    ((surround B U a D).length:ℝ) ≤ B.length + a.length * maxPrice + D.length := by
  rw [surround,append_cost,append_cost,Nat.cast_add,Nat.cast_add]
  exact add_le_add (add_le_add le_rfl (chain_price U a hc)) le_rfl

theorem surround_error (B : Circuit N) (U : α → Circuit N) (a : List α) (D : Circuit N)
    (v : List α → I → Fin n → Space N) {x y : I → Fin n → Space N}
    (hB : CircuitBound B x (v []) δ)
    (h : ∀ (as : List α) (j : α), CircuitBound (U j) (v as) (v (j::as)) ε)
    (hD : CircuitBound D (v a) y σ) :
    CircuitBound (surround B U a D) x y (δ+a.length*ε+σ) :=
  circuit_append (circuit_append hB (chain_error U a v h)) hD

theorem surround_bridge (B : Circuit N) (U : α → Circuit N) (a : List α) (D : Circuit N)
    (v : List α → I → Fin n → Space N) {x w y : I → Fin n → Space N} {β : ℝ}
    (hB : CircuitBound B x (v []) δ)
    (h : ∀ (as : List α) (j : α), CircuitBound (U j) (v as) (v (j::as)) ε)
    (hw : CoherentBound (fun i z => v a i z - w i z) β) (hD : CircuitBound D w y σ) :
    CircuitBound (surround B U a D) x y (δ+a.length*ε+β+σ) := by
  have hm := circuit_append hB (chain_error U a v h)
  have hm' : CircuitBound (B ++ chain U a) x w (δ+a.length*ε+β) :=
    coherent_triangle (x:=fun i z => run (B ++ chain U a) (x i z)) (y:=v a) (z:=w) hm hw
  exact circuit_append hm' hD

theorem surround_reference (B : Circuit N) (U : α → Circuit N) (a : List α) (D : Circuit N)
    (v : List α → I → Fin n → Space N) (x y : I → Fin n → Space N) {maxPrice : ℝ}
    (hc : ∀ j, ((U j).length:ℝ) ≤ maxPrice)
    (hB : let e := fun i => ∑ z, ‖run B (x i z) - v [] i z‖^2
      Summable e ∧ √(∑' i, e i) ≤ δ)
    (h : ∀ (as : List α) (j : α),
      let e := fun i => ∑ z, ‖run (U j) (v as i z) - v (j::as) i z‖^2
      Summable e ∧ √(∑' i, e i) ≤ ε)
    (hD : let e := fun i => ∑ z, ‖run D (v a i z) - y i z‖^2
      Summable e ∧ √(∑' i, e i) ≤ σ) :
    let C := surround B U a D
    let e := fun i => ∑ z, ‖run C (x i z) - y i z‖^2
    (C.length:ℝ) ≤ B.length + a.length*maxPrice + D.length ∧
      Summable e ∧ √(∑' i, e i) ≤ δ+a.length*ε+σ :=
  ⟨surround_price B U a D hc,surround_error B U a D v hB h hD⟩

theorem sandwich_reference (B : Circuit N) (U : α → Circuit N) (a : List α)
    (v : List α → I → Fin n → Space N) (x y : I → Fin n → Space N) {maxPrice : ℝ}
    (hc : ∀ j, ((U j).length:ℝ) ≤ maxPrice)
    (hB : CircuitBound B x (v []) δ)
    (h : ∀ (as : List α) (j : α), CircuitBound (U j) (v as) (v (j::as)) ε)
    (hD : CircuitBound (dagger B) (v a) y δ) :
    let C := surround B U a (dagger B)
    (C.length:ℝ) ≤ 2*(B.length:ℝ) + a.length*maxPrice ∧
      CircuitBound C x y (2*δ+a.length*ε) := by
  have hc' := surround_price B U a (dagger B) hc
  rw [dagger_cost] at hc'
  exact ⟨hc'.trans_eq (by ring),
    circuit_weaken (surround_error B U a (dagger B) v hB h hD) (by linarith)⟩

end FourierSchur.PulseGrid

end
end

-- Small Uniform Response Bank
section

/-! # Direct addresses for the chunk-pair program, including a shared clean scratch bank -/
set_option autoImplicit false
set_option maxHeartbeats 65000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

open SmallValid (Chunks Raw flagPrice)
abbrev replyWidth (k m n : ℕ) := labelBits k+(1+replyScratch k m n)

theorem rowBit_pair (i : Fin (m+1)) (j : Fin (n+1)) :
    rowBit n i j = finProdFinEquiv (i,j) := by
  apply Fin.ext
  change i.val*(n+1)+j.val = j.val+(n+1)*i.val
  ring

theorem cell_index (i i' : Fin (m+1)) (j j' : Fin (n+1)) :
    rowBit n i j = rowBit n i' j' ↔ i = i' ∧ j = j' := by
  constructor
  · intro h
    rw [rowBit_pair,rowBit_pair] at h
    exact Prod.mk.inj (finProdFinEquiv.injective h)
  · rintro ⟨rfl,rfl⟩;rfl

def replyCell (k : ℕ) (i : Fin (m+1)) (j : Fin (n+1)) : Fin (replyWidth k m n) :=
  ⟨labelBits k+1+(rowBit n i j).val, by
    have := (rowBit n i j).isLt
    unfold replyWidth replyScratch;omega⟩

theorem cell_eq (k : ℕ) (i i' : Fin (m+1)) (j j' : Fin (n+1)) :
    replyCell k i j = replyCell k i' j' ↔ i = i' ∧ j = j' := by
  rw [← cell_index,Fin.ext_iff,Fin.ext_iff]
  exact Nat.add_left_cancel_iff

def replyTemp (k m n : ℕ) (i : Fin (pairNodes k m)) : Fin (replyWidth k m n) :=
  ⟨labelBits k+1+area m n+i.val,by
    have hi := i.isLt
    unfold pairNodes at hi
    unfold replyWidth replyScratch;omega⟩

def bankWith {H : ℕ} (j : Fin (n+1))
    (x : Fin (m+1) → Fin (N+(1+H))) (y : Fin t → Fin (N+(1+H)))
    (hx : ∀ i, (x i).val = N+1+(rowBit n i j).val)
    (hy : ∀ i, (y i).val = N+1+area m n+i.val) : BankMap N m t (N+(1+H)) := {
  input := left N (1+H)
  target := x
  temp := y
  extra := wire N H
  it := by
    intro a b e
    have h : a.val = (x b).val := congrArg Fin.val e
    rw [hx] at h;omega
  iw := by
    intro a b e
    have h : a.val = (y b).val := congrArg Fin.val e
    rw [hy] at h;omega
  tw := by
    intro a b e
    have h := congrArg Fin.val e
    rw [hx,hy] at h;omega
  te := by
    intro e
    have h : N = (x 0).val := congrArg Fin.val e
    rw [hx] at h;omega
  we := by
    intro a e
    have h : N = (y a).val := congrArg Fin.val e
    rw [hy] at h;omega
  ti := by
    intro i i' he
    have h := congrArg Fin.val he
    rw [hx,hx] at h
    exact ((cell_index i i' j j).mp (Fin.ext (Nat.add_left_cancel h))).1
  wi := by
    intro i i' he
    have h := congrArg Fin.val he
    rw [hy,hy] at h
    exact Fin.ext (Nat.add_left_cancel h) }

def responseBank (k m : ℕ) (j : Fin (n+1)) :
    BankMap (labelBits k) m (pairNodes k m) (replyWidth k m n) :=
  bankWith j (fun i => replyCell k i j) (replyTemp k m n) (fun _ => rfl) (fun _ => rfl)

def slotPlan (j : Fin (n+1)) (p : ReplyProgram k m) := traceOf p (responseBank k m j)
def slotGate (j : Fin (n+1)) (p : ReplyProgram k m) := emitPlan (slotPlan j p)

theorem programFee (p : Program n (m+1) t) (e : BankMap n m t N) :
    m+1 ≤ (emitPlan (traceOf p e)).length ∧ (emitPlan (traceOf p e)).length ≤ 12*t+(m+1) := by
  have h := emitPlan_cost (traceOf p e)
  rwa [traceOf_count] at h

theorem pairFee (x m : ℕ) : 12*(16*x)+(m+1) = 192*x+(m+1) := by omega

theorem slot_cost (j : Fin (n+1)) (p : ReplyProgram k m) :
    m+1 ≤ (slotGate j p).length ∧ (slotGate j p).length ≤ 192*flagPrice k (m+1)+(m+1) := by
  rw [← pairFee]
  exact programFee p (responseBank k m j)

theorem execute_bank {p : Program n (m+1) t} {e : BankMap n m t N}
    {x : Bits n} {y : Bits (m+1)} {v : Bits N} (he : p.eval x = y)
    (hv : v ∘ e.input = x) (ht : ZeroOn e.temp v) :
    ∃ u, run (emitPlan (traceOf p e)) (ket v) = ket u ∧
      (∀ r, u (e.target r) = (v (e.target r) ^^ y r)) ∧ Frame e.target v u := by
  obtain ⟨u,hu,eu,fu⟩ := traceOf_run p e v ht
  rw [hv,he] at eu
  exact ⟨u,hu,eu,fu⟩

theorem slot_run_basis {c : Chunks k (n+1) (m+1)} {i : ℕ} {j : Fin (n+1)}
    {p : ReplyProgram k m} (h : SlotRule c i j p) (z : Raw k) (v : Bits (replyWidth k m n))
    (hv : v ∘ (responseBank k m j).input = BitCircuit.code (A:=Raw k) z)
    (ht : ZeroOn (responseBank k m j).temp v) :
    ∃ y, run (emitPlan (traceOf p (responseBank k m j))) (ket v) = ket y ∧
      (∀ r, y ((responseBank k m j).target r) = (v ((responseBank k m j).target r) ^^ responsesAt c i z j r)) ∧
      Frame (responseBank k m j).target v y :=
  execute_bank (n:=labelBits k) (m:=m) (t:=pairNodes k m) (N:=replyWidth k m n)
    (e:=responseBank k m j) (p:=p) (x:=BitCircuit.code (A:=Raw k) z)
    (y:=responsesAt c i z j) (v:=v) (h z) hv ht

theorem response_input (k m : ℕ) (j : Fin (n+1)) :
    (responseBank k m j).input = left (labelBits k) (1+replyScratch k m n) := rfl

theorem response_target (k m : ℕ) (j : Fin (n+1)) :
    (responseBank k m j).target = (fun r => replyCell k (m:=m) r j) := rfl

theorem response_temp (k m : ℕ) (j : Fin (n+1)) :
    (responseBank k m j).temp = replyTemp k m n := rfl

theorem response_gate (j : Fin (n+1)) (p : ReplyProgram k m) :
    emitPlan (traceOf p (responseBank k m j)) = slotGate j p := rfl

theorem slot_run_exact {c : Chunks k (n+1) (m+1)} {i : ℕ} {j : Fin (n+1)}
    {p : ReplyProgram k m} (h : SlotRule c i j p) (z : Raw k) (v : Bits (replyWidth k m n))
    (hv : v ∘ left (labelBits k) (1+replyScratch k m n) = BitCircuit.code (A:=Raw k) z)
    (ht : ZeroOn (replyTemp k m n) v) :
    ∃ y, run (slotGate j p) (ket v) = ket y ∧
      (∀ r, y (replyCell k r j) = (v (replyCell k r j) ^^ responsesAt c i z j r)) ∧
      Frame (fun r => replyCell k (m:=m) r j) v y := by
  rw [← response_input k m j] at hv
  rw [← response_temp k m j] at ht
  have he := slot_run_basis h z v hv ht
  rw [response_gate,response_target] at he
  exact he

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Chain Pad
section

/-! # One common physical width for a family of separately compiled gate lists -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.PulseGrid
open Model Finset
open scoped Classical Real
variable {I α E : Type*} {n N : ℕ} {ε δ σ : ℝ}

open PulseCompact
variable {m M : ℕ}

def extendCircuit (hw : m ≤ N) (U : Circuit m) : Circuit N :=
  Control.place ((Control.flat m (N-m)).trans (finCongr (Nat.add_sub_of_le hw))) U

theorem extend_length (hw : m ≤ N) (U : Circuit m) :
    (extendCircuit hw U).length = U.length := Control.place_length _ _

theorem extend_action (hw : m ≤ N) (U : Circuit m) (x : Space m) :
    run (extendCircuit hw U) (ReachPad hw x) = ReachPad hw (run U x) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hw
  have he (b : ℕ) (h : m+b = m+a) :
      Control.place ((Control.flat m b).trans (finCongr h)) U = Control.place (Control.flat m a) U := by
    obtain rfl := Nat.add_left_cancel h
    rfl
  rw [extendCircuit,he,ReachPad_add]
  exact CountLayout.active (Control.flat m a) U x

theorem extend_defect (h : m ≤ M) (hw : M ≤ N) (U : Circuit M) (x y : Space m) :
    ‖defect (extendCircuit hw U) (h.trans hw) x y‖ = ‖defect U h x y‖ := by
  rw [defect,defect,← ReachPad_comp h hw,← ReachPad_comp h hw,extend_action,← map_sub,
    LinearIsometry.norm_map]

def padColumns (hw : m ≤ N) (x : I → Fin n → Space m) := fun i z => ReachPad hw (x i z)

theorem pad_error (hw : m ≤ N) {x y : I → Fin n → Space m}
    (h : CoherentBound (fun i z => x i z - y i z) ε) :
    CoherentBound (fun i z => padColumns hw x i z - padColumns hw y i z) ε := by
  simpa only [CoherentBound,padColumns,← map_sub,LinearIsometry.norm_map] using h

theorem extend_bound (hw : m ≤ N) {U : Circuit m} {x y : I → Fin n → Space m}
    (h : CircuitBound U x y ε) :
    CircuitBound (extendCircuit hw U) (padColumns hw x) (padColumns hw y) ε := by
  simpa only [CircuitBound,CoherentBound,padColumns,extend_action,← map_sub,
    LinearIsometry.norm_map] using h

theorem extend_bound_defect (h : m ≤ M) (hw : M ≤ N) (U : Circuit M)
    {x y : I → Fin n → Space m}
    (he : CoherentBound (fun i z => defect U h (x i z) (y i z)) ε) :
    CircuitBound (extendCircuit hw U) (padColumns (h.trans hw) x) (padColumns (h.trans hw) y) ε := by
  change CoherentBound (fun i z => defect (extendCircuit hw U) (h.trans hw) (x i z) (y i z)) ε
  simpa only [CoherentBound,extend_defect h hw] using he

variable [Fintype α]

def chainWidth (m : ℕ) (W : α → ℕ) := max m (univ.sup W)

theorem chain_base (m : ℕ) (W : α → ℕ) : m ≤ chainWidth m W := le_max_left _ _

theorem chain_room (m : ℕ) (W : α → ℕ) (j : α) : W j ≤ chainWidth m W :=
  (le_sup (f:=W) (mem_univ j)).trans (le_max_right _ _)

theorem chain_width_le (W : α → ℕ) (hm : m ≤ N) (hW : ∀ j, W j ≤ N) :
    chainWidth m W ≤ N := max_le hm (Finset.sup_le fun j _ => hW j)

def placedLayers (m : ℕ) {W : α → ℕ} (U : ∀ j, Circuit (W j)) :=
  fun j => extendCircuit (chain_room m W j) (U j)

theorem placed_bound {W : α → ℕ} (hW : ∀ j, m ≤ W j) (U : ∀ j, Circuit (W j))
    (v : List α → I → Fin n → Space m)
    (h : ∀ (as : List α) (j : α),
      CoherentBound (fun i z => defect (U j) (hW j) (v as i z) (v (j::as) i z)) ε)
    (as : List α) (j : α) :
    CircuitBound (placedLayers m U j) (padColumns (chain_base m W) (v as))
      (padColumns (chain_base m W) (v (j::as))) ε :=
  extend_bound_defect (hW j) (chain_room m W j) (U j) (x:=v as) (y:=v (j::as)) (h as j)

end FourierSchur.PulseGrid

end
end

-- Small Uniform Slot Table
section

/-! # A full rectangular table by a sequential cyclic use of one scratch bank -/
set_option autoImplicit false
set_option maxHeartbeats 210000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

open SmallValid (Chunks Raw flagPrice)
abbrev SlotTable (k m n : ℕ) := Fin (n+1) → ReplyProgram k m

def slotAt (P : SlotTable k m n) (r : ℕ) := slotGate (item n r) (P (item n r))
def slotPrefix (P : SlotTable k m n) (r : ℕ) := (List.range r).flatMap (slotAt P)
def slotTable (P : SlotTable k m n) : ReplyGate k m n := slotPrefix P (n+1)

theorem slotTable_cost (P : SlotTable k m n) : (slotTable P).length ≤ replyFee k m n := by
  have h (r : ℕ) : (slotPrefix P r).length ≤ r*(192*flagPrice k (m+1)+(m+1)) := by
    induction r with
    | zero => exact Nat.zero_le _
    | succ r ih =>
      rw [slotPrefix,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,
        ← slotPrefix,Nat.succ_mul]
      exact Nat.add_le_add ih (slot_cost _ _).2
  exact h _

variable {H : ℕ}

def FlatSite (m n N H : ℕ) := Fin (m+1) → Fin (n+1) → Fin (N+(1+H))

def CompleteSlots (a : FlatSite m n N H) (x : Bits N) (F : ReplyTable m n)
    (r : ℕ) (v : Bits (N+(1+H))) :=
  (v ∘ left N (1+H) = x) ∧ v (wire N H) = false ∧
  (∀ l j, v (a l j) = if j.val < r then F j l else false) ∧
  ∀ j, N+1+area m n ≤ j.val → v j = false

variable {A : FlatSite m n N H} {x : Bits N} {F : ReplyTable m n}
    {V : Fin (n+1) → Circuit (N+(1+H))}
def SlotRow (n : ℕ) (b : Fin (m+1) → Fin (N+(1+H))) (x : Bits N)
    (f : Fin (m+1) → Bool) (U : Circuit (N+(1+H))) :=
  ∀ v, v ∘ left N (1+H) = x → (∀ u, N+1+area m n ≤ u.val → v u = false) →
    ∃ y, run U (ket v) = ket y ∧ (∀ r, y (b r) = (v (b r) ^^ f r)) ∧ Frame b v y

def SlotSpec (A : FlatSite m n N H) (x : Bits N) (F : ReplyTable m n)
    (V : Fin (n+1) → Circuit (N+(1+H))) :=
  ∀ j, SlotRow n (fun r => A r j) x (F j) (V j)

def SiteRule (A : FlatSite m n N H) :=
  ∀ i j, (A i j).val = N+1+(rowBit n i j).val

theorem matrix_initial (ha : SiteRule A) (x : Bits N) (F : ReplyTable m n) :
    CompleteSlots A x F 0 (join x (zeros (1+H))) := by
  refine ⟨funext (join_left _ _),join_right _ _ _,?_,fun j hj => bank_zero _ j (by omega)⟩
  intro l j
  rw [if_neg (Nat.not_lt_zero _)]
  exact bank_zero _ _ (by rw [ha];omega)

theorem matrix_next (ha : SiteRule A) (h : SlotSpec A x F V)
    {r : ℕ} {v : Bits (N+(1+H))} (hr : r < n+1) (hv : CompleteSlots A x F r v) :
    ∃ y, run (V (item n r)) (ket v) = ket y ∧ CompleteSlots A x F (r+1) y := by
  have hi : (item n r).val = r := min_eq_left (by omega)
  obtain ⟨y,hy,ey,fy⟩ := h (item n r) v hv.1 hv.2.2.2
  refine ⟨y,hy,?_,?_,?_,?_⟩
  · have he : Apart (left N (1+H)) (fun i => A i (item n r)) := by
      intro a b e
      have he : a.val = (A b (item n r)).val := congrArg Fin.val e
      rw [ha] at he;omega
    exact (fy.read he).trans hv.1
  · rw [fy _ (fun l e => by
      have he : (A l (item n r)).val = N := congrArg Fin.val e
      rw [ha] at he;omega)]
    exact hv.2.1
  · intro l j
    by_cases he : j = item n r
    · subst j
      rw [ey,hv.2.2.1,if_neg (by omega),Bool.false_xor,if_pos (by omega)]
    · have hj : j.val ≠ r := fun e => he (Fin.ext (e.trans hi.symm))
      have hne : ∀ a, A a (item n r) ≠ A l j := by
        intro a e
        have hu : (A a (item n r)).val = (A l j).val := congrArg Fin.val e
        rw [ha,ha] at hu
        exact he ((cell_index _ _ _ _).mp (Fin.ext (Nat.add_left_cancel hu))).2.symm
      rw [fy _ hne,hv.2.2.1]
      split_ifs <;> first | rfl | omega
  · intro j hj
    rw [fy j (fun a e => by
      have he : (A a (item n r)).val = j.val := congrArg Fin.val e
      rw [ha] at he;omega)]
    exact hv.2.2.2 j hj

theorem matrix_run (ha : SiteRule A) (h : SlotSpec A x F V) {r : ℕ} (hr : r ≤ n+1) :
    ∃ v, run ((List.range r).flatMap (fun i => V (item n i)))
      (ket (join x (zeros (1+H)))) = ket v ∧ CompleteSlots A x F r v := by
  induction r with
  | zero => exact ⟨_,rfl,matrix_initial ha x F⟩
  | succ r ih =>
    obtain ⟨v,hv,ev⟩ := ih (by omega)
    obtain ⟨y,hy,ey⟩ := matrix_next ha h (by omega : r < n+1) ev
    refine ⟨y,?_,ey⟩
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,run_append,hv,hy]

theorem matrix_done (ha : SiteRule A) (h : SlotSpec A x F V) :
    ∃ v, run ((List.range (n+1)).flatMap (fun i => V (item n i)))
      (ket (join x (zeros (1+H)))) = ket v ∧ v (wire N H) = false ∧
      (∀ i : Fin (area m n), ∀ j, j.val = N+1+i.val → v j = packedRows F i) ∧
      ∀ j, N+1+area m n ≤ j.val → v j = false := by
  obtain ⟨v,hv,ev⟩ := matrix_run ha h le_rfl
  refine ⟨v,hv,ev.2.1,?_,ev.2.2.2⟩
  intro b j hj
  let p : Fin (m+1) × Fin (n+1) := finProdFinEquiv.symm b
  have hh : rowBit n p.1 p.2 = b := (rowBit_pair _ _).trans (finProdFinEquiv.apply_symm_apply b)
  have he : j = A p.1 p.2 := by
    apply Fin.ext
    rw [ha,hh]
    exact hj
  rw [he,ev.2.2.1,if_pos p.2.isLt]
  rfl

theorem matrix_record {B : Type} [BitCircuit.Encoding B] {G : B → ReplyTable m n}
    {A : FlatSite m n (BitCircuit.width B) H}
    {V : Fin (n+1) → Circuit (BitCircuit.width B+(1+H))} (ha : SiteRule A)
    (h : ∀ z, SlotSpec A (BitCircuit.code z) (G z) V) :
    Records G ((List.range (n+1)).flatMap (fun i => V (item n i))) :=
  fun z => matrix_done ha (h z)

theorem replyTemp_zero {v : Bits (replyWidth k m n)}
    (hz : ∀ j, labelBits k+1+area m n ≤ j.val → v j = false) : ZeroOn (replyTemp k m n) v := by
  intro l
  exact hz (replyTemp k m n l) (show labelBits k+1+area m n ≤ labelBits k+1+area m n+l.val from
    Nat.le_add_right _ _)

theorem wiring_row {p : Program N (m+1) t} {e : BankMap N m t (N+(1+H))}
    {f : Fin (m+1) → Bool} (he : p.eval x = f)
    (hi : e.input = left N (1+H)) (ht : ∀ j, N+1+area m n ≤ (e.temp j).val) :
    SlotRow (N:=N) (H:=H) n e.target x f (emitPlan (traceOf p e)) := by
  intro v hv hz
  apply execute_bank (e:=e) (p:=p) he
  · rw [hi];exact hv
  · exact fun j => hz _ (ht j)

theorem ready_column {c : Chunks k (n+1) (m+1)} {i : ℕ} {P : SlotTable k m n}
    (h : ∀ j, SlotRule c i j (P j)) (z : Raw k) (j : Fin (n+1)) :
    SlotRow (N:=labelBits k) (H:=replyScratch k m n) n
      (fun l => replyCell k (m:=m) l j) (BitCircuit.code (A:=Raw k) z) (responsesAt c i z j) (slotGate j (P j)) := by
  have ht : ∀ a, labelBits k+1+area m n ≤ ((responseBank k m j).temp a).val := by
    rw [response_temp]
    intro a
    exact Nat.le_add_right _ a.val
  have he := wiring_row (N:=labelBits k) (m:=m) (t:=pairNodes k m) (H:=replyScratch k m n)
    (n:=n) (e:=responseBank k m j) (p:=P j) (x:=BitCircuit.code (A:=Raw k) z)
    (f:=responsesAt c i z j) (h j z) (response_input _ _ _) ht
  rw [response_gate,response_target] at he
  exact he

theorem slot_spec {c : Chunks k (n+1) (m+1)} {i : ℕ} {P : SlotTable k m n}
    (h : ∀ j, SlotRule c i j (P j)) (z : Raw k) :
    SlotSpec (N:=labelBits k) (H:=replyScratch k m n) (m:=m) (n:=n)
      (fun l j => replyCell k l j) (BitCircuit.code (A:=Raw k) z) (responsesAt c i z)
      (fun j => slotGate j (P j)) :=
  ready_column (k:=k) (m:=m) (n:=n) (c:=c) (i:=i) (P:=P) h z

theorem table_valid {c : Chunks k (n+1) (m+1)} {i : ℕ} {P : SlotTable k m n}
    (h : ∀ j, SlotRule c i j (P j)) : ReplyCorrect c i (slotTable P) :=
  ⟨slotTable_cost P,matrix_record (B:=Raw k) (m:=m) (n:=n) (H:=replyScratch k m n)
    (G:=responsesAt c i) (A:=fun l j => replyCell k l j) (V:=fun j => slotGate j (P j))
    (fun _ _ => rfl) (slot_spec (c:=c) (i:=i) (P:=P) h)⟩

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Chain Physical
section

/-! # Dense gate list with arbitrary ancillary widths in the individual group calls -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.PulseGrid
open Model Finset
open scoped Classical Real
variable {I α E : Type*} {n N : ℕ} {ε δ σ : ℝ}

open PulseCompact
variable [Fintype α] {m : ℕ} {W : α → ℕ} {maxPrice : ℝ}

def jointChain (B : Circuit m) (U : ∀ j, Circuit (W j)) (a : List α) (D : Circuit m) :=
  surround (extendCircuit (chain_base m W) B) (placedLayers m U) a
    (extendCircuit (chain_base m W) D)

theorem joint_price (B : Circuit m) (U : ∀ j, Circuit (W j)) (a : List α) (D : Circuit m)
    (hc : ∀ j, ((U j).length:ℝ) ≤ maxPrice) :
    ((jointChain B U a D).length:ℝ) ≤ B.length + a.length*maxPrice + D.length := by
  have hp (j : α) : ((placedLayers m U j).length:ℝ) ≤ maxPrice := by
    rw [placedLayers,extend_length]
    exact hc j
  simpa only [jointChain,extend_length] using
    surround_price (extendCircuit (chain_base m W) B) (placedLayers m U) a
      (extendCircuit (chain_base m W) D) hp

theorem joint_error (B : Circuit m) (U : ∀ j, Circuit (W j)) (a : List α) (D : Circuit m)
    (hW : ∀ j, m ≤ W j) (v : List α → I → Fin n → Space m) {x y : I → Fin n → Space m}
    (hB : CircuitBound B x (v []) δ)
    (h : ∀ (as : List α) (j : α),
      CoherentBound (fun i z => defect (U j) (hW j) (v as i z) (v (j::as) i z)) ε)
    (hD : CircuitBound D (v a) y σ) :
    CoherentBound (fun i z => defect (jointChain B U a D) (chain_base m W) (x i z) (y i z))
      (δ+a.length*ε+σ) :=
  surround_error _ (placedLayers m U) a _ (fun as => padColumns (chain_base m W) (v as))
    (extend_bound _ hB) (placed_bound hW U v h) (extend_bound _ hD)

theorem joint_bridge (B : Circuit m) (U : ∀ j, Circuit (W j)) (a : List α) (D : Circuit m)
    (hW : ∀ j, m ≤ W j) (v : List α → I → Fin n → Space m)
    {x w y : I → Fin n → Space m} {β : ℝ}
    (hB : CircuitBound B x (v []) δ)
    (h : ∀ (as : List α) (j : α),
      CoherentBound (fun i z => defect (U j) (hW j) (v as i z) (v (j::as) i z)) ε)
    (hw : CoherentBound (fun i z => v a i z - w i z) β) (hD : CircuitBound D w y σ) :
    CoherentBound (fun i z => defect (jointChain B U a D) (chain_base m W) (x i z) (y i z))
      (δ+a.length*ε+β+σ) :=
  surround_bridge _ (placedLayers m U) a _ (fun as => padColumns (chain_base m W) (v as))
    (extend_bound _ hB) (placed_bound hW U v h) (pad_error _ hw) (extend_bound _ hD)

theorem joint_reference (B : Circuit m) (U : ∀ j, Circuit (W j)) (a : List α)
    (hW : ∀ j, m ≤ W j) (v : List α → I → Fin n → Space m) (x y : I → Fin n → Space m)
    (hc : ∀ j, ((U j).length:ℝ) ≤ maxPrice)
    (hB : CircuitBound B x (v []) δ)
    (h : ∀ (as : List α) (j : α),
      CoherentBound (fun i z => defect (U j) (hW j) (v as i z) (v (j::as) i z)) ε)
    (hD : CircuitBound (dagger B) (v a) y δ) :
    let C := jointChain B U a (dagger B)
    let e := fun i => ∑ z, ‖defect C (chain_base m W) (x i z) (y i z)‖^2
    (C.length:ℝ) ≤ 2*(B.length:ℝ) + a.length*maxPrice ∧
      Summable e ∧ √(∑' i, e i) ≤ 2*δ+a.length*ε := by
  have hp := joint_price B U a (dagger B) hc
  have he := joint_error B U a (dagger B) hW v hB h hD
  rw [dagger_cost] at hp
  exact ⟨hp.trans_eq (by ring),he.1,he.2.trans_eq (by ring)⟩

theorem joint_fin {g : ℕ} {W : Fin g → ℕ} (B : Circuit m) (U : ∀ j, Circuit (W j))
    (hW : ∀ j, m ≤ W j) (v : List (Fin g) → I → Fin n → Space m)
    (x w y : I → Fin n → Space m) {β : ℝ}
    (hc : ∀ j, ((U j).length:ℝ) ≤ maxPrice)
    (hB : CircuitBound B x (v []) δ)
    (h : ∀ (as : List (Fin g)) (j : Fin g),
      CoherentBound (fun i z => defect (U j) (hW j) (v as i z) (v (j::as) i z)) ε)
    (hw : CoherentBound (fun i z => v (univ : Finset (Fin g)).toList i z - w i z) β)
    (hD : CircuitBound (dagger B) w y δ) :
    let C := jointChain B U (univ : Finset (Fin g)).toList (dagger B)
    let e := fun i => ∑ z, ‖defect C (chain_base m W) (x i z) (y i z)‖^2
    (C.length:ℝ) ≤ 2*(B.length:ℝ) + g*maxPrice ∧
      Summable e ∧ √(∑' i, e i) ≤ 2*δ+g*ε+β := by
  have hp := joint_price B U (univ : Finset (Fin g)).toList (dagger B) hc
  have he := joint_bridge B U (univ : Finset (Fin g)).toList (dagger B) hW v hB h hw hD
  rw [dagger_cost,length_toList,card_univ,Fintype.card_fin] at hp
  rw [length_toList,card_univ,Fintype.card_fin] at he
  exact ⟨hp.trans_eq (by ring),he.1,he.2.trans_eq (by ring)⟩

end FourierSchur.PulseGrid

end
end

-- Small Uniform Slot TM
section

/-! # Definition 2.1 for the rectangular response table from the two flat instruction lookups -/
set_option autoImplicit false
set_option maxHeartbeats 210000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

theorem wide_response (k m n : ℕ) : 3 ≤ replyWidth k m n := by
  unfold replyWidth replyScratch; omega

variable {s r v : ℕ → ℕ}
theorem replyWidth_fast (hs : Fast s) (hr : Fast r) (hv : Fast v) :
    Fast (fun q => replyWidth (s q) (r q) (v q)) :=
  nplus (labelBits_fast.comp hs) (nplus (fast_const 1) (replyScratch_fast hs hr hv))

theorem replyCell_fast {l : ∀ q, Fin (r q+1)} {j : ∀ q, Fin (v q+1)}
    (hs : Fast s) (hv : Fast v) (hl : Fast (fun q => (l q).val))
    (hj : Fast (fun q => (j q).val)) :
    Fast (fun q => (replyCell (s q) (l q) (j q)).val) :=
  nplus (succ_fast.comp (labelBits_fast.comp hs)) (nplus (nprod hl (succ_fast.comp hv)) hj)

theorem selected_cell {f : ℕ → ℕ} (hf : Fast f) :
    Fast (fun z : ℕ => (item (f z.unpair.1) z.unpair.2).val) :=
  fast_two (f:=min) min_fast TMPair.unpair.snd (hf.comp TMPair.unpair.fst)

theorem slot_destination (j : Fin (n+1)) (p : ReplyProgram k m) (l : Fin (m+1)) :
    ((slotPlan j p).send.dst l).val = (replyCell k l j).val := by
  rw [slotPlan,traceOf_dst,response_target]

theorem slot_commands (j : Fin (n+1)) (p : ReplyProgram k m) :
    (slotPlan j p).cmds.length = pairNodes k m := traceOf_count p (responseBank _ _ _)

def targetCell (r t j l : ℕ) := labelBits r+1+(l*(t+1)+j)

theorem tap_location (j : Fin (n+1)) (p : ReplyProgram k m) (i : Fin (m+1)) :
    ((slotPlan j p).send.dst i).val = targetCell k n j.val i.val := slot_destination j p i

def SlotFast (j : ∀ q, Fin (v q+1)) (p : ∀ q, ReplyProgram (s q) (r q)) : Prop :=
  PlanFast (w:=fun q => replyWidth (s q) (r q) (v q)) (v:=r)
    (fun _ => wide_response _ _ _) (fun q => slotPlan (j q) (p q))

theorem uniform_slotGate {j : ∀ q, Fin (v q+1)} {p : ∀ q, ReplyProgram (s q) (r q)}
    (hs : Fast s) (hr : Fast r) (hv : Fast v)
    (hp : SlotFast j p) :
    Uniform parameters (fun q => replyWidth (s q) (r q) (v q))
      (fun q => slotGate (j q) (p q)) :=
  uniform_emitPlan (r:=fun q => slotPlan (j q) (p q)) (replyWidth_fast hs hr hv) hr
    (fun _ => wide_response _ _ _) hp

def TableFast (P : ∀ q, SlotTable (s q) (r q) (v q)) :=
  SlotFast (s:=fun z => s z.unpair.1) (r:=fun z => r z.unpair.1) (v:=fun z => v z.unpair.1)
    (fun z => item (v z.unpair.1) z.unpair.2)
    (fun z => P z.unpair.1 (item (v z.unpair.1) z.unpair.2))

theorem uniform_slotTable {P : ∀ q, SlotTable (s q) (r q) (v q)}
    (hs : Fast s) (hr : Fast r) (hv : Fast v) (hp : TableFast P) :
    Uniform parameters (fun q => replyWidth (s q) (r q) (v q))
      (fun q => slotTable (P q)) := by
  have hh := uniform_slotGate (j:=fun z => item (v z.unpair.1) z.unpair.2)
    (p:=fun z => P z.unpair.1 (item (v z.unpair.1) z.unpair.2))
    (hs.comp TMPair.unpair.fst) (hr.comp TMPair.unpair.fst) (hv.comp TMPair.unpair.fst)
    hp
  refine uniform_range (fun q => slotAt (P q)) (replyWidth_fast hs hr hv) (succ_fast.comp hv) ?_ hh
  intro q
  have h := row_count (slotAt (P q)) (List.range (v q+1)) (fun j _ =>
    (Nat.succ_pos _).trans_le (slot_cost (item (v q) j) (P q (item (v q) j))).1)
  rwa [List.length_range] at h

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Chain Guard
section

/-! # The transition from the guarded group product to the next physical prefix -/
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseGrid
open Model Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}

theorem cells_contract (κ : ℕ) (p : Pulse g r) (v w : HaarPulse.Pulse.W k l g r) :
    ‖inBasisCells κ k l p v - inBasisCells κ k l p w‖ ≤ ‖v-w‖ := by
  let A := encodeBasis (2^κ) k l g r p.momentum
  let J := jointData k l g r
  let R := wordAction k l p false
  have hR (x : States k l g r) : ‖R x‖ = ‖x‖ := by
    change ‖routeBasis k l p x‖ = _
    rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),routeBasis_inner,← norm_eq_sqrt_re_inner (𝕜:=ℂ)]
  have he : inBasisCells κ k l p v - inBasisCells κ k l p w =
      allCells (fun z => J (R (A (v-w) z))) := by
    simp only [inBasisCells,changedCells,allCells,PulseCompact.join,TensorCall.controlled,
      one_smul,← sum_sub_distrib,A,J,R,map_sub,PiLp.sub_apply]
  rw [he]
  refine le_trans ?_ (encodeBasis_norm (2^κ) p.momentum (v-w))
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [allCells,join_mass _ (grid_inj g r κ),PiLp.norm_sq_eq_of_L2]
  simp only [LinearIsometry.norm_map,hR]
  exact le_rfl

theorem cells_coherent (κ : ℕ) (p : Pulse g r)
    (x y : I → Multi (Fin n) (HaarPulse.Pulse.W k l g r))
    (h : (Summable fun i => ‖x i - y i‖^2) ∧ √(∑' i, ‖x i - y i‖^2) ≤ ε) :
    CoherentBound (fun i z => inBasisCells κ k l p (x i z) - inBasisCells κ k l p (y i z)) ε := by
  have hp (i : I) : ∑ z, ‖inBasisCells κ k l p (x i z) - inBasisCells κ k l p (y i z)‖^2 ≤
      ‖x i - y i‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact sum_le_sum fun z _ => pow_le_pow_left₀ (norm_nonneg _)
      (cells_contract (k:=k) (l:=l) κ p (x i z) (y i z)) 2
  have hs := Summable.of_nonneg_of_le (fun _ => sum_nonneg fun _ _ => sq_nonneg _) hp h.1
  exact ⟨hs,(Real.sqrt_le_sqrt (hs.tsum_le_tsum hp h.1)).trans h.2⟩

def prefixCells (κ k l b : ℕ) (p : Pulse g r) (t : ℝ) (as : List (Fin g))
    (v : HaarPulse.Pulse.W k l g r) :=
  inBasisCells κ k l p (groupProduct (guardedBlock k l p b t) as v)

theorem guard_transition (κ : ℕ)
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero (g*r) := chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ duration L c)
    (hA : Real.exp (A+4*(a+1)) ≤ L) :
    let op := chosen r (chosen_count hg) dual
    let v := fun j i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t j
    let R := prefixCells κ k l (capacity r L c) (op (p h)) (t h) univ.toList
    CoherentBound (fun i z => R (v h i z) - inBasisCells κ k l (op (p h)) (v (h+1) i z))
      (2*Real.exp (-(A*L))) := by
  intro op v R
  have he := schedule_grouped_error (k:=k) (l:=l) (h:=h) hg hr dual dist x p t
    hL ha hl hD hC hd hh hk hk' hx ht (p h) (t h) hA
  exact cells_coherent (k:=k) (l:=l) (n:=dist.n) (I:=I) κ (op (p h))
    (fun i => repeatU (Fin dist.n) (groupedPulse k l (op (p h)) (capacity r L c) (t h)) (v h i))
    (v (h+1)) he

end FourierSchur.PulseGrid

end
end

-- Pulse Grid Chain Time
section

/-! # A concatenation indexed by pulse time with one common clean workspace -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.PulseGrid
open Model Finset
open scoped Classical Real
variable {I α E : Type*} {n N : ℕ} {ε δ σ : ℝ}

open PulseCompact
variable {m h : ℕ} {W : ℕ → ℕ}

def timeList (N : ℕ) (U : ∀ j, Circuit (W j)) : (h : ℕ) → (∀ j < h, W j ≤ N) → Circuit N
  | 0, _ => []
  | h+1, hw => timeList N U h (fun j hj => hw j (Nat.lt_succ_of_lt hj)) ++
      extendCircuit (hw h (Nat.lt_succ_self _)) (U h)

theorem timeList_length (U : ∀ j, Circuit (W j)) (hw : ∀ j < h, W j ≤ N) :
    (timeList N U h hw).length = ∑ j ∈ range h, (U j).length := by
  induction h with
  | zero => simp [timeList]
  | succ h ih => rw [timeList,append_cost,extend_length,ih,sum_range_succ]

theorem timeList_error (U : ∀ j, Circuit (W j)) (hw : ∀ j < h, W j ≤ N)
    (hm : m ≤ N) (hl : ∀ j < h, m ≤ W j) (v : ℕ → I → Fin n → Space m)
    (ε : ℕ → ℝ)
    (he : ∀ j (hj : j < h),
      CoherentBound (fun i z => defect (U j) (hl j hj) (v j i z) (v (j+1) i z)) (ε j)) :
    CoherentBound (fun i z => defect (timeList N U h hw) hm (v 0 i z) (v h i z))
      (∑ j ∈ range h, ε j) := by
  induction h with
  | zero =>
    rw [sum_range_zero]
    exact circuit_idle (padColumns hm (v 0))
  | succ h ih =>
    rw [timeList,sum_range_succ]
    have h₁ := ih (fun j hj => hw j (Nat.lt_succ_of_lt hj))
      (fun j hj => hl j (Nat.lt_succ_of_lt hj)) (fun j hj => he j (Nat.lt_succ_of_lt hj))
    have h₂ := extend_bound_defect (hl h (Nat.lt_succ_self h)) (hw h (Nat.lt_succ_self h)) (U h)
      (x:=v h) (y:=v (h+1)) (he h (Nat.lt_succ_self _))
    exact circuit_append (x:=padColumns hm (v 0)) (y:=padColumns hm (v h))
      (w:=padColumns hm (v (h+1))) (C:=timeList N U h (fun j hj => hw j (Nat.lt_succ_of_lt hj)))
      h₁ h₂

def trackWidth (m h : ℕ) (W : ℕ → ℕ) := max m ((range h).sup W)

theorem track_base (m h : ℕ) (W : ℕ → ℕ) : m ≤ trackWidth m h W := le_max_left _ _

theorem track_room (m h : ℕ) (W : ℕ → ℕ) (j : ℕ) (hj : j < h) :
    W j ≤ trackWidth m h W := (le_sup (f:=W) (mem_range.mpr hj)).trans (le_max_right _ _)

theorem track_width_le (W : ℕ → ℕ) (hm : m ≤ N) (hW : ∀ j < h, W j ≤ N) :
    trackWidth m h W ≤ N := max_le hm (Finset.sup_le fun j hj => hW j (mem_range.mp hj))

def timeCircuit (m h : ℕ) (U : ∀ j, Circuit (W j)) :=
  timeList (trackWidth m h W) U h (track_room m h W)

theorem time_price (m : ℕ) (U : ∀ j, Circuit (W j)) {P : ℝ}
    (hp : ∀ j < h, ((U j).length:ℝ) ≤ P) :
    ((timeCircuit m h U).length:ℝ) ≤ h * P := by
  rw [timeCircuit,timeList_length,Nat.cast_sum]
  refine (sum_le_sum (s:=range h) (g:=fun _ => P) (fun j hj => hp j (mem_range.mp hj))).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]

theorem time_error (U : ∀ j, Circuit (W j)) (hl : ∀ j < h, m ≤ W j)
    (v : ℕ → I → Fin n → Space m)
    (he : ∀ j (hj : j < h),
      CoherentBound (fun i z => defect (U j) (hl j hj) (v j i z) (v (j+1) i z)) ε) :
    CoherentBound (fun i z => defect (timeCircuit m h U) (track_base m h W)
      (v 0 i z) (v h i z)) (h*ε) := by
  have hu := timeList_error U (track_room m h W) (track_base m h W) hl v (fun _ => ε) he
  rw [sum_const,card_range,nsmul_eq_mul] at hu
  exact hu

end FourierSchur.PulseGrid

end
end

-- Small Uniform Slot Family
section

/-! # The actual fixed-size programs and their Bennett compilation at both path endpoints -/
set_option autoImplicit false
set_option maxHeartbeats 210000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

open SmallValid (Chunks Raw flagPrice)

theorem nodes_pos (k m : ℕ) : 0 < pairNodes k m := by
  unfold pairNodes flagPrice
  positivity

theorem dummy_slot (k m : ℕ) : Nonempty (ReplyProgram k m) := by
  let p : Program (labelBits k) (m+1) 1 := .step (.const false) (.outputs (fun _ => 0))
  obtain ⟨q,_⟩ := exact_nodes p (nodes_pos k m)
  exact ⟨q⟩

abbrev Programs := ∀ k, ℕ → SlotTable k (subRows k) (subCols k)
def ProgramsValid (P : Programs) : Prop :=
  ∀ k, ∀ hk : 0 < k, ∀ i j, SlotRule (blocksOf hk) i j (P k i j)

def ProgramsFast (P : Programs) : Prop :=
  TableFast (s:=fun z => z.unpair.1) (r:=fun z => subRows z.unpair.1)
    (v:=fun z => subCols z.unpair.1) (fun z => P z.unpair.1 z.unpair.2)

theorem programs_exist : ∃ P, ProgramsValid P := by
  have h (k : ℕ) (hk : 0 < k) (i : ℕ) (j : Fin (subCols k+1)) :=
    slot_exists (blocksOf hk)
      (show subRows k+1 ≤ k by rw [subRows_eq];exact SmallValid.span_le hk) i j
  let P : Programs := fun k i j =>
    if hk : 0 < k then (h k hk i j).choose else Classical.choice (dummy_slot _ _)
  refine ⟨P,fun k hk i j => ?_⟩
  dsimp only [P]
  rw [dif_pos hk]
  exact (h k hk i j).choose_spec

def compilePairs (P : Programs) : QueryLists := fun k i => slotTable (P k i)

theorem compilePairs_valid {P : Programs} (h : ProgramsValid P) : QueryValid (compilePairs P) :=
  fun k hk i => table_valid (h k hk i)

theorem compilePairs_uniform {P : Programs} (h : ProgramsFast P) : QueryGenerated (compilePairs P) :=
  uniform_slotTable (P:=fun z => P z.unpair.1 z.unpair.2) TMPair.unpair.fst
    (subRows_fast.comp TMPair.unpair.fst) (subCols_fast.comp TMPair.unpair.fst) h

def compiledFamily (R : LocalLists) (P : Programs) := withQueries R (compilePairs P)

theorem compiledFamily_exists : ∃ R P, LocalValid R ∧ ProgramsValid P ∧
    Correct (compiledFamily R P) ∧ Bounds (compiledFamily R P) := by
  obtain ⟨R,h⟩ := local_lists_exist
  obtain ⟨P,hp⟩ := programs_exist
  have hc := built_correct (runInputs_valid (routed_valid (withChecks_valid h (compilePairs_valid hp))))
  exact ⟨R,P,h,hp,hc,bounds hc⟩

theorem compiledFamily_uniform {R : LocalLists} {P : Programs} (h : LocalValid R)
    (hv : ProgramsValid P) (hp : LocalPrinted R) (hf : ProgramsFast P) :
    Uniform parameters work (assemble (compiledFamily R P)) ∧
    Uniform parameters work (fun q => dagger (assemble (compiledFamily R P) q)) ∧
    Bounds (compiledFamily R P) :=
  printed_queries h (compilePairs_valid hv) hp (compilePairs_uniform hf)

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Chain Prepare
section

/-! # Encoded preparation, exact pulse schedules and contraction of endpoint errors -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseGrid
open Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature PaddedPhysical
open Model (run Circuit)
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}
variable {y u : ℝ}

def samplePrepared (κ k l g r : ℕ) (d dual : Bool) (dist : Haar.Design (g*r))
    (x : States k l g r) (z : Fin dist.n) :=
  initialGrid κ k l g r d ((preparation k l g r dual dist x) z)

def traceLabels (L : ℕ) (dual : Bool) (y : ℝ) :=
  fun j => (backwards firstChoice (Pulse.reverseWord (schedule L dual y)) j).1

def traceTimes (L : ℕ) (dual : Bool) (y u : ℝ) :=
  times firstChoice (Pulse.reverseWord (schedule L dual y)) u

theorem traceTimes_bound (hL : 240 ≤ L) (hu : |u| ≤ ((L:ℝ)^(smallPower A a))⁻¹)
    (dual : Bool) (y : ℝ) (i : ℕ) :
    |traceTimes L dual y u i| ≤ duration L countPower := by
  refine (times_bound _ _ _ _).trans ?_
  rw [Pulse.charge_reverse]
  exact (mul_le_mul_of_nonneg_left (schedule_budget hL dual y).2 (abs_nonneg u)).trans
    (PaddedPhysical.scale_bound hL hu)

theorem initial_contract (κ : ℕ) (d : Bool) (v w : HaarPulse.Pulse.W k l g r) :
    ‖initialGrid κ k l g r d v - initialGrid κ k l g r d w‖ ≤ ‖v-w‖ := by
  rw [initialGrid,initialGrid,← map_sub,LinearIsometry.norm_map,← map_sub]
  exact encodeBasis_norm (2^κ) d (v-w)

theorem initial_square (κ : ℕ) (d : Bool)
    (v w : Multi (Fin n) (HaarPulse.Pulse.W k l g r)) :
    ∑ z, ‖initialGrid κ k l g r d (v z) - initialGrid κ k l g r d (w z)‖^2 ≤ ‖v-w‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact sum_le_sum fun z _ => pow_le_pow_left₀ (norm_nonneg _)
    (initial_contract (k:=k) (l:=l) (g:=g) (r:=r) κ d (v z) (w z)) _

theorem prepare_zero (κ : ℕ) (d dual : Bool) (dist : Haar.Design (g*r)) (x : States k l g r)
    (op : PulseChoice → Pulse g r) (p : ℕ → PulseChoice) (t : ℕ → ℝ) (z : Fin dist.n) :
    initialGrid κ k l g r d (pulseState (k:=k) (l:=l) (g:=g) (r:=r)
      dual dist x (op ∘ p) t 0 z) = samplePrepared κ k l g r d dual dist x z := rfl

theorem prepared_last (dual : Bool) (dist : Haar.Design (g*r)) (x : States k l g r)
    (op : PulseChoice → Pulse g r) (L : ℕ) (y u : ℝ) :
    pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist x (op ∘ traceLabels L dual y)
      (traceTimes L dual y u) (schedule L dual y).length =
      Duhamel.evolve (E:=PaddedPhysical.Space k l g r dist.n) (flow k l dist.n op)
        (schedule L dual y) u (preparation k l g r dual dist x) :=
  (evolve_prepare (k:=k) (l:=l) (g:=g) (r:=r) dual dist x op firstChoice (schedule L dual y) u).symm

end FourierSchur.PulseGrid

end
end

-- Pulse Grid Chain Schedule
section

/-! # Coherent composition of both changes of basis, all group calls and the overflow estimate -/
set_option autoImplicit false
set_option maxHeartbeats 3050000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseGrid
open Model Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}

abbrev basisWidth (κ k l g r : ℕ) := gridBits g r κ + pairBits k l g r

theorem prefix_empty (κ b : ℕ) (p : Pulse g r) (t : ℝ) (v : HaarPulse.Pulse.W k l g r) :
    prefixCells κ k l b p t [] v = inBasisCells κ k l p v := rfl

theorem chain_schedule
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero (g*r) := chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h+1 ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h+1, |t i| ≤ duration L c)
    (hA : 0 < A) (he : Real.exp (A+4*(a+1)) ≤ L) (d : Bool)
    {W : Fin g → ℕ} (U : ∀ j, Circuit (W j)) {maxPrice : ℝ}
    (hc : ∀ j, ((U j).length:ℝ) ≤ maxPrice)
    (hW : ∀ j, basisWidth (2*clockDepth a A L c) k l g r ≤ W j)
    (hU : let κ := 2*clockDepth a A L c
          let op := chosen r (chosen_count hg) dual
          let v := fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t h
          let y := fun as i z => prefixCells κ k l (capacity r L c) (op (p h)) (t h) as (v i z)
          ∀ (as : List (Fin g)) (j : Fin g),
            CoherentBound (fun i z => defect (U j) (hW j) (y as i z) (y (j::as) i z)) ε) :
    let κ := 2*clockDepth a A L c
    let op := chosen r (chosen_count hg) dual
    let v := fun j i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t j
    let B := physicalStep κ k l (b:=bits L c D - Moments.groupBits K (bits L c D))
      (t:=Moments.groupBits K (bits L c D)) hg hr (p h) d
    let Q := jointChain B U (univ : Finset (Fin g)).toList (dagger B)
    let X := fun j i z => initialGrid κ k l g r d (v j i z)
    let e := fun i => ∑ z, ‖defect Q (chain_base (basisWidth κ k l g r) W)
      (X h i z) (X (h+1) i z)‖^2
    (Q.length:ℝ) ≤ 2*(B.length:ℝ) + g*maxPrice ∧
      Summable e ∧ √(∑' i, e i) ≤ 4*Real.exp (-(A*L)) + g*ε := by
  intro κ op v B Q X e
  let y := fun as i z => prefixCells κ k l (capacity r L c) (op (p h)) (t h) as (v h i z)
  let w := fun i z => inBasisCells κ k l (op (p h)) (v (h+1) i z)
  have hh' : h ≤ cap L c := (Nat.le_succ _).trans hh
  have ht' : ∀ i < h, |t i| ≤ duration L c := fun i hi => ht i (Nat.lt_succ_of_lt hi)
  have hz := (step_reference (k:=k) (l:=l) (h:=h) hg hr dual dist x p t hL ha hD
      hh' hk hk' hx ht' (p h) d hA).1
  have h₀ : CircuitBound B (X h) (y []) (Real.exp (-(A*L))) := by
    simp only [y,prefix_empty]
    exact hz
  have hr' := (step_reference (k:=k) (l:=l) (h:=h+1) hg hr dual dist x p t hL ha hD
      hh hk hk' hx ht (p h) d hA).2
  have h₁ : CircuitBound (dagger B) w (X (h+1)) (Real.exp (-(A*L))) := hr'
  have h₂ := guard_transition (k:=k) (l:=l) (h:=h) κ hg hr dual dist x p t
    hL ha hl hD hC hd hh' hk hk' hx ht' he
  have h₃ := joint_fin B U hW y (X h) w (X (h+1)) hc h₀ hU h₂ h₁
  exact ⟨h₃.1,h₃.2.1,h₃.2.2.trans_eq (by ring)⟩

end FourierSchur.PulseGrid

end
end

-- Small Uniform Slot Data
section

/-! # Binary access to the controls and final sources suffices for the physical program -/
set_option autoImplicit false
set_option maxHeartbeats 210000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

variable {w l t r : ℕ → ℕ}

def NANDFields (h : ∀ q, 3 ≤ w q) (e : ∀ q, BankMap (l q) (r q) (t q) (w q))
    (p : ∀ q, Program (l q) (r q+1) (t q)) : Prop :=
  TapFast (w:=fun z => w z.unpair.1) (fun z =>
    tapAt (h z.unpair.1) (traceOf (p z.unpair.1) (e z.unpair.1)).cmds z.unpair.2) ∧
  Fast (fun z : ℕ =>
    ((traceOf (p z.unpair.1) (e z.unpair.1)).send.src (item (r z.unpair.1) z.unpair.2)).val)

def writePositions (b : ∀ q, Fin (r q+1) → Fin (w q)) :=
  Fast (fun z : ℕ => (b z.unpair.1 (item (r z.unpair.1) z.unpair.2)).val)

theorem printer_fields {h : ∀ q, 3 ≤ w q} {e : ∀ q, BankMap (l q) (r q) (t q) (w q)}
    {p : ∀ q, Program (l q) (r q+1) (t q)}
    {b : ∀ q, Fin (r q+1) → Fin (w q)} (ht : Fast t)
    (hb : writePositions b) (he : ∀ q, (e q).target = b q) (hp : NANDFields h e p) :
    PlanFast h (fun q => traceOf (p q) (e q)) := by
  refine ⟨?_,hp.1,hp.2,?_⟩
  · simp only [traceOf_count]
    exact ht
  · simp only [traceOf_dst,he]
    exact hb

def replySources {s v : ℕ → ℕ} (j : ∀ q, Fin (v q+1)) (p : ∀ q, ReplyProgram (s q) (r q)) :=
  NANDFields (l:=fun q => labelBits (s q)) (r:=r) (t:=fun q => pairNodes (s q) (r q))
    (w:=fun q => replyWidth (s q) (r q) (v q)) (fun _ => wide_response _ _ _)
    (fun q => responseBank (s q) (r q) (j q)) p

variable {s v : ℕ → ℕ}
theorem destinations_fast {j : ∀ q, Fin (v q+1)}
    (hs : Fast s) (hr : Fast r) (hv : Fast v) (hj : Fast (fun q => (j q).val)) :
    writePositions (r:=r) (w:=fun q => replyWidth (s q) (r q) (v q))
      (fun q i => replyCell (s q) i (j q)) :=
  replyCell_fast (s:=fun z => s z.unpair.1) (r:=fun z => r z.unpair.1)
    (v:=fun z => v z.unpair.1) (l:=fun z => item (r z.unpair.1) z.unpair.2)
    (j:=fun z => j z.unpair.1) (hs.comp TMPair.unpair.fst) (hv.comp TMPair.unpair.fst)
    (selected_cell hr) (hj.comp TMPair.unpair.fst)

theorem from_sources {j : ∀ q, Fin (v q+1)} {p : ∀ q, ReplyProgram (s q) (r q)}
    (hs : Fast s) (hr : Fast r) (hv : Fast v) (hj : Fast (fun q => (j q).val))
    (hp : replySources j p) : SlotFast j p :=
  printer_fields (l:=fun q => labelBits (s q)) (r:=r) (t:=fun q => pairNodes (s q) (r q))
    (w:=fun q => replyWidth (s q) (r q) (v q)) (h:=fun _ => wide_response _ _ _)
    (e:=fun q => responseBank (s q) (r q) (j q)) (p:=p)
    (b:=fun q i => replyCell (s q) i (j q)) (pairNodes_fast hs hr)
    (destinations_fast (j:=j) hs hr hv hj)
    (fun q => response_target (s q) (r q) (j q)) hp

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Endpoint
section

/-! # Coherent Gaussian preparation and reset at the endpoints of the physical circuit -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open Control (flat place)
open ShuffleLift (slot slot_run)
open ExactThree (ket zeroBits)

theorem left_run {b a : ℕ} (c : Circuit b) (v : Space b) (w : Space a) :
    Model.run (place (flat b a) c) (withSeed v w) = withSeed (Model.run c v) w := by
  have e (y : Space b) : withSeed y w =
      ∑ j : Bits a, w j • slot (flat b a) j y := by
    simpa only [id_eq,NandCompiler.expand] using withSeed_sum y id (fun j => w j)
  rw [e,e (Model.run c v)]
  simp only [map_sum,map_smul,slot_run]

theorem left_norm {b a : ℕ} (v v' : Space b) (w : Space a) :
    ‖withSeed v w - withSeed v' w‖ = ‖v-v'‖ * ‖w‖ := by
  rw [← withSeed_norm]
  simp only [withSeed,PiLp.sub_apply,sub_smul,sum_sub_distrib]

def blank (κ k l g r : ℕ) (dual : Bool) (dist : Haar.Design (g*r)) (v : States k l g r)
    (z : Fin dist.n) :=
  withSeed (ket (zeroBits (gridBits g r κ)))
    (jointData k l g r (seededData dual dist v z))

def excite (κ k l : ℕ) (c : Circuit (gridBits g r κ)) :=
  place (flat (gridBits g r κ) (pairBits k l g r)) c

theorem excite_length (κ k l : ℕ) (c : Circuit (gridBits g r κ)) :
    (excite (g:=g) (r:=r) κ k l c).length = c.length := Control.place_length _ _

theorem excite_at (κ : ℕ) (c : Circuit (gridBits g r κ)) (dual : Bool)
    (dist : Haar.Design (g*r)) (v : States k l g r) (z : Fin dist.n) :
    ‖Model.run (excite (g:=g) (r:=r) κ k l c) (blank κ k l g r dual dist v z) -
      samplePrepared κ k l g r false dual dist v z‖ =
      ‖Model.run c (ket (zeroBits _)) - bank κ g r‖ * ‖seededData dual dist v z‖ := by
  have h : samplePrepared κ k l g r false dual dist v z =
      withSeed (bank κ g r) (jointData k l g r (seededData dual dist v z)) :=
    vacuum (k:=k) (l:=l) (g:=g) (r:=r) κ false (seededData dual dist v z)
  rw [h,blank,excite,left_run,left_norm,LinearIsometry.norm_map]

theorem seeded_mass (dual : Bool) {s : ℕ} (dist : Haar.Design s)
    (v : HaarPair.PairSpace k l s) :
    ∑ z, ‖seededData dual dist v z‖^2 = ‖v‖^2 := by
  have hn (z : Fin dist.n) : ‖seededData dual dist v z‖^2 = dist.p z * ‖v‖^2 := by
    rw [seededData,InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),HaarPair.basisChange_inner,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),norm_smul,mul_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (dist.nonneg z)]
  simp only [hn,← sum_mul,dist.total,one_mul]

theorem excite_reference {I : Type*} (κ : ℕ) (c : Circuit (gridBits g r κ)) (dual : Bool)
    (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) :
    CircuitBound (excite (g:=g) (r:=r) κ k l c)
      (fun i => blank κ k l g r dual dist (x i))
      (fun i => samplePrepared κ k l g r false dual dist (x i))
      ‖Model.run c (ket (zeroBits _)) - bank κ g r‖ := by
  simp only [CircuitBound,CoherentBound,excite_at,mul_pow,← mul_sum,seeded_mass]
  have h := hx.mul_left (‖Model.run c (ket (zeroBits _)) - bank κ g r‖^2)
  exact ⟨h.summable,by rw [h.tsum_eq,mul_one,Real.sqrt_sq (norm_nonneg _)]⟩

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Pulse Grid Chain Orbit
section

/-! # One full scheduled word compared to the ideal quartic orbit in the encoded seed space -/
set_option autoImplicit false
set_option maxHeartbeats 910000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseGrid
open Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature PaddedPhysical
open Model (run Circuit)
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}
variable {y u : ℝ}

theorem on_set_zero (T S : States k l g r →ₗ[ℂ] PaddedPhysical.Space k l g r n)
    (h : ∀ x, SetZero x → ‖x‖ = 1 → ‖T x - S x‖ ≤ ε)
    (x : States k l g r) (hx : SetZero x) :
    ‖T x - S x‖ ≤ ‖x‖ * ε := by
  by_cases hz : x = 0
  · simp [hz]
  have hp := norm_pos_iff.mpr hz
  let a := (‖x‖:ℂ)⁻¹
  have ha : ‖a‖ = ‖x‖⁻¹ := by
    rw [show a = _ from (rfl : a = (‖x‖:ℂ)⁻¹),norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hp.le]
  have he := h (a • x) (hx.smul a) (by rw [norm_smul,ha,inv_mul_cancel₀ hp.ne'])
  rw [map_smul,map_smul,← smul_sub,norm_smul,ha] at he
  exact (inv_mul_le_iff₀ hp).mp he

theorem sample_linear_bound (κ : ℕ) (d : Bool)
    (T S : States k l g r →ₗ[ℂ] PaddedPhysical.Space k l g r n)
    (h : ∀ x, SetZero x → ‖x‖ = 1 → ‖T x - S x‖ ≤ ε)
    (x : I → States k l g r) (hx : ∀ i, SetZero (x i)) (hn : HasSum (fun i => ‖x i‖^2) 1)
    (hε : 0 ≤ ε) :
    CoherentBound (fun i z => initialGrid κ k l g r d (T (x i) z) -
      initialGrid κ k l g r d (S (x i) z)) ε := by
  have hb (i : I) : 0 ≤ ‖T (x i) - S (x i)‖ ∧ ‖T (x i) - S (x i)‖ ≤ ‖x i‖ * ε := by
    have hh := on_set_zero (k:=k) (l:=l) (g:=g) (r:=r) (n:=n) (ε:=ε) T S h (x i) (hx i)
    exact ⟨norm_nonneg _,hh⟩
  have ht := sum_control (fun i => ‖T (x i) - S (x i)‖) (fun i => ‖x i‖) hn hε hb
  have hp := fun i => initial_square (k:=k) (l:=l) (g:=g) (r:=r) κ d (T (x i)) (S (x i))
  have hs := Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hp ht.1
  exact ⟨hs,(Real.sqrt_le_sqrt (hs.tsum_le_tsum hp ht.1)).trans ht.2⟩

theorem orbit_reference (κ : ℕ) (d : Bool) [NeZero g] [NeZero r]
    (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (hx : ∀ i, SetZero (x i)) (hn : HasSum (fun i => ‖x i‖^2) 1)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (y u : ℝ) (hu : |u| ≤ ((L:ℝ)^(smallPower A (a+1)))⁻¹) :
    let op := chosen r (chosen_count hg) dual
    let v := fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i)
      (op ∘ traceLabels L dual y) (traceTimes L dual y u) (schedule L dual y).length
    CoherentBound (fun i z => initialGrid κ k l g r d (v i z) -
      samplePrepared κ k l g r d dual dist (orbit dual y (x i) (u^4)) z) (Real.exp (-A*L)) := by
  intro op v
  let P := preparation k l g r dual dist
  let T := (Duhamel.evolve (E:=PaddedPhysical.Space k l g r dist.n) (flow k l dist.n op)
    (schedule L dual y) u).comp P
  let S := P.comp (QueryFlow.pulse (skewBlock k l (g*r) dual y) (u^4))
  obtain ⟨hm,hs,_⟩ := chosen_regime hL ha hD hg hr
  have h (w : States k l g r) (hw : SetZero w) (hn : ‖w‖ = 1) :
      ‖T w - S w‖ ≤ Real.exp (-A*L) := by
    have hh := continuous_step (k:=k) (l:=l) (g:=g) (r:=r) (a:=a+1) (A:=A) (σ:=u)
      (chosen_count hg) dual y dist w hw hL (by linarith) hl hm hs hC hd hk hk' hn hu
    exact hh
  have hv (i : I) : v i = T (x i) := prepared_last (k:=k) (l:=l) (g:=g) (r:=r)
    dual dist (x i) op L y u
  simp only [hv]
  exact sample_linear_bound (k:=k) (l:=l) (g:=g) (r:=r) (n:=dist.n) κ d T S h x hx hn (Real.exp_pos _).le

end FourierSchur.PulseGrid

end
end

-- Pulse Grid Chain Repeat
section

/-! # Reuse one physical word and its workspace for every subdivision -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseGrid
open Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature PaddedPhysical
open Model (run Circuit)
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}
variable {y u : ℝ}

variable {N m : ℕ}

def repetition (U : Circuit N) : ℕ → Circuit N
  | 0 => []
  | j+1 => repetition U j ++ U

theorem repetition_length (U : Circuit N) (n : ℕ) :
    (repetition U n).length = n*U.length := by
  induction n with
  | zero => simp [repetition]
  | succ n ih => rw [repetition,Model.append_cost,ih,Nat.succ_mul]

theorem repeat_reference (U : Circuit N) (hw : m ≤ N) (v : ℕ → I → Fin n → Model.Space m)
    (h : ℕ) (he : ∀ j, j < h →
      CoherentBound (fun i z => defect U hw (v j i z) (v (j+1) i z)) ε) :
    CoherentBound (fun i z => defect (repetition U h) hw (v 0 i z) (v h i z)) (h*ε) := by
  induction h with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact circuit_idle (padColumns hw (v 0))
  | succ h ih =>
    rw [repetition,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact circuit_append (C:=repetition U h) (D:=U) (x:=padColumns hw (v 0))
      (y:=padColumns hw (v h)) (w:=padColumns hw (v (h+1)))
      (ih (fun j hj => he j (Nat.lt_succ_of_lt hj))) (he h (Nat.lt_succ_self h))

theorem seeded_repeat (κ : ℕ) (d dual : Bool) (dist : Haar.Design (g*r))
    (U : Circuit N) (hw : gridBits g r κ + pairBits k l g r ≤ N)
    (y : ℝ) (m : ℕ) (hm : 0 < m) (x : I → States k l g r)
    (hx : ∀ i, SetZero (x i)) (hn : HasSum (fun i => ‖x i‖^2) 1)
    (he : ∀ w : I → States k l g r, (∀ i, SetZero (w i)) →
      HasSum (fun i => ‖w i‖^2) 1 →
      CoherentBound (fun i z => defect U hw
        (samplePrepared κ k l g r d dual dist (w i) z)
        (samplePrepared κ k l g r d dual dist
          (orbit dual y (w i) (PaddedTime.scale y m ^ 4)) z)) ε) :
    CoherentBound (fun i z => defect (repetition U m) hw
      (samplePrepared κ k l g r d dual dist (x i) z)
      (samplePrepared κ k l g r d dual dist
        (QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y (x i)) z))
      (m*ε) := by
  let f := fun w : States k l g r => orbit dual y w (PaddedTime.scale y m ^ 4)
  let v := fun j i => f^[j] (x i)
  have hv (j : ℕ) (i : I) : SetZero (v j i) ∧ ‖v j i‖ = ‖x i‖ := by
    induction j with
    | zero => exact ⟨hx i,rfl⟩
    | succ j ih =>
      have heq : v (j+1) i = f (v j i) := Function.iterate_succ_apply' f j (x i)
      rw [heq]
      exact ⟨ih.1.orbit _ _ _,(orbit_norm _ _ _ _).trans ih.2⟩
  let S := fun j i z => samplePrepared κ k l g r d dual dist (v j i) z
  have hs (j : ℕ) (_ : j < m) :
      CoherentBound (fun i z => defect U hw (S j i z) (S (j+1) i z)) ε := by
    have hnorm : HasSum (fun i => ‖v j i‖^2) 1 := by
      simpa only [fun i => (hv j i).2] using hn
    have hS : S (j+1) = fun i z => samplePrepared κ k l g r d dual dist (f (v j i)) z := by
      funext i z
      simp only [S,v,Function.iterate_succ_apply']
    rw [hS]
    exact he (v j) (fun i => (hv j i).1) hnorm
  have hh := repeat_reference U hw S m hs
  have hend (i : I) : v m i =
      QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y (x i) :=
    orbit_end dual y m hm (x i)
  have hS : S m = fun i z => samplePrepared κ k l g r d dual dist
      (QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y (x i)) z := by
    funext i z
    simp only [S,hend]
  rw [hS] at hh
  exact hh

end FourierSchur.PulseGrid

end
end

-- Pulse Grid Chain Track
section

/-! # A whole sequence of physical pulses, including every return to the fixed grid basis -/
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseGrid
open Model Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}

variable {b u : ℕ} {W : ℕ → Fin g → ℕ}

def timeBlock (κ k l : ℕ) (hg : g = 2^b) (hr : r = 2^u)
    (p : ℕ → PulseChoice) (d : Bool) (U : ∀ s j, Circuit (W s j)) (s : ℕ) :=
  let B := physicalStep κ k l hg hr (p s) d
  jointChain B (U s) (univ : Finset (Fin g)).toList (dagger B)

def track (κ k l h : ℕ) (hg : g = 2^b) (hr : r = 2^u)
    (p : ℕ → PulseChoice) (d : Bool) (U : ∀ s j, Circuit (W s j)) :=
  timeCircuit (basisWidth κ k l g r) h (timeBlock κ k l hg hr p d U)

theorem trackPad (κ k l g r h : ℕ) (W : ℕ → Fin g → ℕ) :
    basisWidth κ k l g r ≤ trackWidth (basisWidth κ k l g r) h
      (fun s => chainWidth (basisWidth κ k l g r) (W s)) :=
  track_base (basisWidth κ k l g r) h (fun s => chainWidth (basisWidth κ k l g r) (W s))

def basisCharge (κ k l g r b : ℕ) :=
  max k l * (b+1) + 4*(g*r)*r * (κ^2+3*κ+2)

theorem physical_charge (κ k l : ℕ) (hg : g = 2^b) (hr : r = 2^u)
    (q : PulseChoice) (d : Bool) :
    (physicalStep κ k l hg hr q d).length ≤ basisCharge κ k l g r b := by
  refine (step_length κ k l hg hr q univ.toList d q.2.2.1).trans ?_
  rw [length_toList,card_univ,axes,basisCharge]
  exact Nat.add_le_add (Nat.mul_le_mul (by split <;> omega) (by split <;> omega)) le_rfl

theorem track_price (κ k l : ℕ) (hg : g = 2^b) (hr : r = 2^u)
    (p : ℕ → PulseChoice) (d : Bool) (U : ∀ s j, Circuit (W s j)) {P : ℝ}
    (hc : ∀ s < h, ∀ j, ((U s j).length:ℝ) ≤ P) :
    ((track κ k l h hg hr p d U).length:ℝ) ≤
      h*(2*(basisCharge κ k l g r b:ℝ) + g*P) := by
  apply time_price
  intro s hs
  let B := physicalStep κ k l hg hr (p s) d
  have hp := joint_price B (U s) (univ : Finset (Fin g)).toList (dagger B) (hc s hs)
  rw [dagger_cost,length_toList,card_univ,Fintype.card_fin] at hp
  have hB : (B.length:ℝ) ≤ basisCharge κ k l g r b := Nat.cast_le.mpr (physical_charge κ k l hg hr _ d)
  exact hp.trans (by linarith)

theorem track_price_dense (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hd : 2^bits L c D ≤ K)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hA : 0 < A) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hk : k ≤ K) (hl : l ≤ K) (p : ℕ → PulseChoice) (d : Bool)
    (U : ∀ s j, Circuit (W s j)) {P : ℝ} (hc : ∀ s < h, ∀ j, ((U s j).length:ℝ) ≤ P) :
    let κ := 2*clockDepth a A L c
    let Q := track κ k l h (b:=bits L c D - Moments.groupBits K (bits L c D))
      (u:=Moments.groupBits K (bits L c D)) hg hr p d U
    (Q.length:ℝ) ≤ h*(2*K*clockFactor a A c*L + 64*K*(clockFactor a A c)^2*(L:ℝ)^2 + g*P) := by
  intro κ Q
  apply time_price
  intro s hs
  let B := physicalStep κ k l (b:=bits L c D - Moments.groupBits K (bits L c D))
    (t:=Moments.groupBits K (bits L c D)) hg hr (p s) d
  have hp := joint_price B (U s) (univ : Finset (Fin g)).toList (dagger B) (hc s hs)
  rw [length_toList,card_univ,Fintype.card_fin] at hp
  have hB : ((B.length + (dagger B).length : ℕ):ℝ) ≤
      2*K*clockFactor a A c*L + 64*K*(clockFactor a A c)^2*(L:ℝ)^2 :=
    dense_step_price hg hr hd hL ha hA hD hk hl _ d
  rw [Nat.cast_add] at hB
  exact hp.trans (by linarith)

end FourierSchur.PulseGrid

end
end

-- Small Uniform Merge Layer
section

/-! # An arithmetic address formula for all parallel comparators in the sparse lookup sort -/
set_option autoImplicit false
set_option maxHeartbeats 210000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

open Primitives (width Net sorter merger lastLayer width_pow)

def toRight (b d u : ℕ) : Bool :=
  if b = d then decide (u < b) else if u+d < 2*b then decide (u/d%2 = 1) else false

def toLeft (b d u : ℕ) : Bool :=
  if b = d then decide (b ≤ u) else if d ≤ u then decide (u/d%2 = 0) else false

def lookRight (b d i : ℕ) := toRight b d (i%(2*b))
def lookLeft (b d i : ℕ) := toLeft b d (i%(2*b))

def peer (b d i : ℕ) :=
  if lookRight b d i then i+d else if lookLeft b d i then i-d else i

theorem twice_quot (v d e : ℕ) (he : e < 2) : (2*v+e)/(2*d) = v/d := by
  rw [← Nat.div_div_eq_div_mul]
  congr 1
  omega

theorem twice_rem (v d e : ℕ) (he : e < 2) : (2*v+e)%(2*d) = 2*(v%d)+e := by
  rw [Nat.mod_eq_sub_mul_div,twice_quot v d e he, Nat.mod_eq_sub_mul_div, Nat.mul_assoc]
  have := Nat.mul_div_le v d
  omega

theorem twice_right (b d u e : ℕ) (he : e < 2) :
    toRight (2*b) (2*d) (2*u+e) = toRight b d u := by
  simp only [toRight,twice_quot u d e he]
  split_ifs <;> first | rfl | (apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq];omega)

theorem twice_left (b d u e : ℕ) (he : e < 2) :
    toLeft (2*b) (2*d) (2*u+e) = toLeft b d u := by
  simp only [toLeft,twice_quot u d e he]
  split_ifs <;> first | rfl | (apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq];omega)

theorem enough_left {b d i : ℕ} (h : lookLeft b d i = true) : d ≤ i := by
  have := Nat.mod_le i (2*b)
  unfold lookLeft toLeft at h
  split_ifs at h <;> simp only [decide_eq_true_eq] at h <;> omega

theorem enough_right {b d i : ℕ} (h : lookRight b d i = true) (hi : i < 2*b) : i+d < 2*b := by
  unfold lookRight at h
  rw [Nat.mod_eq_of_lt hi] at h
  unfold toRight at h
  split_ifs at h <;> simp only [decide_eq_true_eq] at h <;> omega

theorem peer_fits (b d i : ℕ) (hi : i < 2*b) : peer b d i < 2*b := by
  unfold peer
  split_ifs with h
  · exact enough_right h hi
  · omega
  · exact hi

variable {α : Type*} [LinearOrder α]

def compareLayer (b d : ℕ) (x : ℕ → α) (i : ℕ) :=
  if lookRight b d i then min (x i) (x (i+d)) else
  if lookLeft b d i then max (x (i-d)) (x i) else x i

theorem layer_lane (b d e : ℕ) (he : e < 2) (x : ℕ → α) (i : ℕ) :
    compareLayer (2*b) (2*d) x (2*i+e) = compareLayer b d (fun t => x (2*t+e)) i := by
  have hr : lookRight (2*b) (2*d) (2*i+e) = lookRight b d i := by
    rw [lookRight,twice_rem _ _ _ he,twice_right _ _ _ _ he];rfl
  have hl : lookLeft (2*b) (2*d) (2*i+e) = lookLeft b d i := by
    rw [lookLeft,twice_rem _ _ _ he,twice_left _ _ _ _ he];rfl
  rw [compareLayer,compareLayer,hr,hl]
  split_ifs with h h'
  · rw [show 2*i+e+2*d = 2*(i+d)+e by omega]
  · have := enough_left h'
    rw [show 2*i+e-2*d = 2*(i-d)+e by omega]
  · rfl

theorem layer_translate (b d t : ℕ) (h : 2*b ∣ t) (x : ℕ → α) (i : ℕ) :
    compareLayer b d x (t+i) = compareLayer b d (fun j => x (t+j)) i := by
  have he : (t+i)%(2*b) = i%(2*b) := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h,Nat.zero_add,Nat.mod_mod]
  have hr : lookRight b d (t+i) = lookRight b d i := by rw [lookRight,he];rfl
  have hl : lookLeft b d (t+i) = lookLeft b d i := by rw [lookLeft,he];rfl
  rw [compareLayer,compareLayer,hr,hl]
  split_ifs with h h'
  · rw [Nat.add_assoc]
  · rw [Nat.add_sub_assoc (enough_left h')]
  · rfl

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Clock
section

/-! # A single precision for oscillator preparation, readout, and all schedule calls -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open HaarFinalParam GaussianPreparation
variable {K L c D b : ℕ} {A a : ℝ}

theorem prep_clock (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hA : 0 < A)
    (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D)) :
    prepError (clockDepth a A L c) g r ≤ Real.exp (-(A*L)) := by
  obtain ⟨hm,hs,_⟩ := chosen_regime hL ha hD hg hr
  have hc := cut_pos hL c
  let _ : NeZero g := ⟨by intro hz; rw [hz,zero_mul] at hm; omega⟩
  let _ : NeZero r := ⟨by intro hz; rw [hz,mul_zero] at hm; omega⟩
  refine le_trans ?_ (loss_clock hL ha hA hs (Nat.zero_le (cap L c)))
  rw [basisLoss,prepError]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_right (by norm_num : (5:ℝ) ≤ 12)
    (Grid.spacing_pos _).le).trans ?_
  apply le_mul_of_one_le_right (by have := Grid.spacing_pos (2^(2*clockDepth a A L c)); positivity)
  simp only [spread,Nat.cast_zero,zero_mul,add_zero]
  exact le_add_of_nonneg_right (by positivity)

theorem prep_dense (hg : g = Moments.groupCount K b) (hr : r = Moments.groupSize K b)
    (hd : 2^b ≤ K) (p : ℕ) :
    prepPrice p g r ≤ 8*K * (3*1500^8 * (p+3)^9) := by
  have hs : g*r*r ≤ 2*K := by rw [hg,hr,Moments.group_partition]; exact Moments.dense_capacity hd
  rw [prepPrice,axes]
  refine Nat.mul_le_mul (by rw [mul_assoc]; omega) ?_
  have h₀ : 1 ≤ 1500^8 * (p+3)^9 := by
    change 0 < _
    positivity
  have hm : realCost p ≤ 2*(p+3) * (1500*(p+3))^8 := by
    unfold realCost MPS.lineCost
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  rw [mul_pow] at hm
  calc
    _ ≤ 2*(p+3)*(1500^8*(p+3)^8)+1500^8*(p+3)^9 := Nat.add_le_add hm h₀
    _ = _ := by ring

theorem prep_cost (hg : g = Moments.groupCount K b) (hr : r = Moments.groupSize K b)
    (hd : 2^b ≤ K) (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hA : 0 < A) :
    (prepPrice (clockDepth a A L c) g r:ℝ) ≤
      24 * K * 1500^8 * (clockFactor a A c)^9 * (L:ℝ)^9 := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (prep_dense hg hr hd (clockDepth a A L c))
  refine h.trans ?_
  rw [show (24:ℝ) * K * 1500^8 * (clockFactor a A c)^9 * (L:ℝ)^9 =
    (8*K)*(3*1500^8*(clockFactor a A c*L)^9) by ring]
  push_cast
  have hu := pow_le_pow_left₀ (by positivity) (clock_upper hL ha hA) 9
  push_cast at hu
  gcongr <;> norm_num

theorem endpoints {I : Type*}
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hA : 0 < A) (hD : (D:ℝ) ≤ Real.exp (a*L)) :
    let p := clockDepth a A L c
    let κ := 2*p
    ∃ C : Circuit (gridBits g r κ + pairBits k l g r),
      C.length ≤ prepPrice p g r ∧ (dagger C).length = C.length ∧
      ∀ (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r),
        HasSum (fun i => ‖x i‖^2) 1 →
        let y := fun i => blank κ k l g r dual dist (x i)
        let z := fun i => samplePrepared κ k l g r false dual dist (x i)
        CircuitBound C y z (Real.exp (-(A*L))) ∧
          CircuitBound (dagger C) z y (Real.exp (-(A*L))) := by
  intro p κ
  obtain ⟨c₀,hc,he⟩ := prepare_bank p g r (clock_bounds hL ha hA).1
  refine ⟨excite (g:=g) (r:=r) κ k l c₀,(excite_length (g:=g) (r:=r) _ _ _ _).trans_le hc,
    dagger_cost _,?_⟩
  intro dual dist x hx y z
  have h := circuit_weaken (excite_reference κ c₀ dual dist x hx)
    (he.trans (prep_clock hL ha hA hD hg hr))
  exact ⟨h,circuit_reverse h⟩

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Original Alphabet Grid Wires
section

/-! # The bitwise wire equivalence from the walk registers to the physical digital data -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open PulseRoutePlace
open Control (flat pack)
open BinaryQFT (number number_injective)
variable {s b : ℕ}

theorem letter_size (e : s = 2^b) : width (Fin (2*s)) = b+1 := by
  change Nat.clog 2 (2*s) = _
  rw [e,← pow_succ',Nat.clog_pow _ _ (by decide)]

theorem number_letter (e : s = 2^b) (x : Bits (b+1)) :
    (OriginalAlphabet.letterIndex e x).val = number x := by
  obtain ⟨u,v,rfl⟩ := GridFlagAux.pack_surj (flat b 1) x
  rw [letterIndex_pack,MPSCoordinates.number_pair]
  change number v + s*number u = _
  rw [e]

theorem number_rename {m n : ℕ} (h : m = n) (x : Bits n) :
    number (x ∘ finCongr h) = number x := by
  subst m
  rfl

theorem letter_wire (e : s = 2^b) (x : Bits (b+1)) (j : Fin (b+1)) :
    code (OriginalAlphabet.letterIndex e x) (finCongr (letter_size e).symm j) = x j := by
  have eq : code (OriginalAlphabet.letterIndex e x) ∘ finCongr (letter_size e).symm = x := by
    apply number_injective
    rw [number_rename,number_fin,number_letter]
  exact congrFun eq j

def pairWire (k l : ℕ) (e : s = 2^b) :
    Fin (dataSize k l b) ≃ Fin (width (WordPair k l s)) :=
  (dataWires k l b).symm.trans ((Equiv.sigmaEquivProd _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (finCongr (letter_size e).symm)).trans
      ((Equiv.sumProdDistrib _ _ _).trans
        ((Equiv.sumCongr (loc (Fin k) _) (loc (Fin l) _)).trans finSumFinEquiv))))

theorem pair_wire_read (e : s = 2^b) (x : Bits (dataSize k l b)) :
    code (pairIndex k l e x) ∘ pairWire k l e = x := by
  funext i
  obtain ⟨⟨a,j⟩,rfl⟩ := (dataWires k l b).surjective i
  let t := finCongr (letter_size e).symm j
  let y := pairIndex k l e x
  change Fin.append (code y.1) (code y.2) (pairWire k l e (dataWires k l b ⟨a,j⟩)) = _
  cases a with
  | inl a =>
    have h : pairWire k l e (dataWires k l b ⟨.inl a,j⟩) =
        Fin.castAdd (width (Word l (2*s))) (loc (Fin k) _ (a,t)) := by
      simp only [pairWire,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    rw [h,Fin.append_left,code_loc]
    exact letter_wire e (GridTensorCore.read (dataWires k l b) x (.inl a)) j
  | inr a =>
    have h : pairWire k l e (dataWires k l b ⟨.inr a,j⟩) =
        Fin.natAdd (width (Word k (2*s))) (loc (Fin l) _ (a,t)) := by
      simp only [pairWire,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    rw [h,Fin.append_right,code_loc]
    exact letter_wire e (GridTensorCore.read (dataWires k l b) x (.inr a)) j

theorem joint_transport (e : g*r = 2^b) (v : States k l g r) :
    PulseRoutePlace.transport (pairWire k l e) (pairEncode k l e v.val) = jointData k l g r v := by
  apply PiLp.ext
  intro y
  let x := y ∘ pairWire k l e
  have hy : y = code (pairIndex k l e x) := by
    funext i
    obtain ⟨j,rfl⟩ := (pairWire k l e).surjective i
    exact (congrFun (pair_wire_read e x) j).symm
  rw [transport_apply,pairEncode_apply]
  change v.val (pairIndex k l e x) = wordRegister (WordPair k l (g*r)) v.val y
  exact (wordRegister_at v.val (pairIndex k l e x)).symm.trans
    (congrArg (fun i => (wordRegister (WordPair k l (g*r)) v.val) i) hy.symm)

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Pulse Grid Chain Trajectory
section

/-! # Coherent seed trajectory with one clock and an arbitrary external reference -/
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseGrid
open Model Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}

set_option maxHeartbeats 2600000

theorem track_reference
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero (g*r) := chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ duration L c)
    (hA : 0 < A) (he : Real.exp (A+4*(a+1)) ≤ L) (d : Bool)
    {W : ℕ → Fin g → ℕ} (U : ∀ s j, Circuit (W s j)) {maxPrice : ℝ}
    (hc : ∀ s < h, ∀ j, ((U s j).length:ℝ) ≤ maxPrice)
    (hW : ∀ s < h, ∀ j, basisWidth (2*clockDepth a A L c) k l g r ≤ W s j)
    (hU : let κ := 2*clockDepth a A L c
          let op := chosen r (chosen_count hg) dual
          let v := fun s i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t s
          ∀ s (hs : s < h),
            let y := fun as i z => prefixCells κ k l (capacity r L c) (op (p s)) (t s) as (v s i z)
            ∀ (as : List (Fin g)) (j : Fin g),
              CoherentBound (fun i z => defect (U s j) (hW s hs j) (y as i z) (y (j::as) i z)) ε) :
    let κ := 2*clockDepth a A L c
    let op := chosen r (chosen_count hg) dual
    let v := fun j i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t j
    let Q := track κ k l h (b:=bits L c D - Moments.groupBits K (bits L c D))
      (u:=Moments.groupBits K (bits L c D)) hg hr p d U
    let X := fun j i z => initialGrid κ k l g r d (v j i z)
    let e := fun i => ∑ z, ‖defect Q (trackPad κ k l g r h W) (X 0 i z) (X h i z)‖^2
    Summable e ∧ √(∑' i, e i) ≤ h*(4*Real.exp (-(A*L))+g*ε) := by
  intro κ op v Q X e
  let F := timeBlock κ k l (b:=bits L c D - Moments.groupBits K (bits L c D))
    (u:=Moments.groupBits K (bits L c D)) hg hr p d U
  have hh' (s : ℕ) (hs : s < h) : s+1 ≤ cap L c := le_trans hs hh
  have ht' (s : ℕ) (hs : s < h) : ∀ i < s+1, |t i| ≤ duration L c :=
    fun i hi => ht _ (lt_of_lt_of_le hi hs)
  have hstep (s : ℕ) (hs : s < h) :
      CoherentBound (fun i z => defect (F s) (chain_base (basisWidth κ k l g r) (W s))
        (X s i z) (X (s+1) i z)) (4*Real.exp (-(A*L))+g*ε) := by
    have hb := chain_schedule (k:=k) (l:=l) (h:=s) (ε:=ε)
      hg hr dual dist x p t hL ha hl hD hC hd (hh' s hs) hk hk' hx (ht' s hs)
      hA he d (U s) (hc s hs) (hW s hs) (hU s hs)
    exact hb.2
  have result := time_error F (fun s (_ : s < h) => chain_base (basisWidth κ k l g r) (W s))
    X hstep
  exact result

end FourierSchur.PulseGrid

end
end

-- Small Uniform Merge Grid
section

/-! # Proof that the address formula realizes Batcher's full recursive merger -/
set_option autoImplicit false
set_option maxHeartbeats 210000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open Primitives (width Net sorter merger lastLayer width_pow)
variable {α : Type*} [LinearOrder α]

def mergeGrid : ℕ → ℕ → (ℕ → α) → ℕ → α
  | 0, d, x => compareLayer d d x
  | k+1, d, x => compareLayer (width (k+1)*d) d (mergeGrid k (2*d) x)

theorem mergeGrid_lane (k d e : ℕ) (he : e < 2) (x : ℕ → α) (i : ℕ) :
    mergeGrid k (2*d) x (2*i+e) = mergeGrid k d (fun t => x (2*t+e)) i := by
  induction k generalizing d i with
  | zero => exact layer_lane _ _ _ he _ _
  | succ k ih =>
    rw [mergeGrid,mergeGrid,show width (k+1)*(2*d) = 2*(width (k+1)*d) by ring,
      layer_lane _ _ _ he]
    rw [funext (ih (2*d))]

theorem mergeGrid_translate (k d t : ℕ) (h : 2*(width k*d) ∣ t) (x : ℕ → α) (i : ℕ) :
    mergeGrid k d x (t+i) = mergeGrid k d (fun j => x (t+j)) i := by
  induction k generalizing d i with
  | zero =>
    rw [width,one_mul] at h
    exact layer_translate _ _ _ h x i
  | succ k ih =>
    rw [mergeGrid,mergeGrid,layer_translate _ _ _ h]
    have he : width k*(2*d) = width (k+1)*d := by rw [width];ring
    rw [funext (ih (2*d) (by rw [he]; exact h))]

theorem last_stage (b : ℕ) (hb : 1 < b) {x y : ℕ → α}
    (h : ∀ i, i < 2*b → x i = y i) (i : ℕ) (hi : i < 2*b) :
    compareLayer b 1 x i = lastLayer b y i := by
  simp only [compareLayer,lastLayer,lookRight,lookLeft,Nat.mod_eq_of_lt hi,toLeft,toRight,
    if_neg (show b ≠ 1 by omega),Nat.div_one,h i hi]
  by_cases hi' : i = 0 ∨ i+1 = 2*b
  · rcases hi' with rfl | h'
    · simp
    · have hv : i%2=1 := by omega
      simp [h',hv]
  · have h₁ : i+1 < 2*b := by omega
    have h₂ : 1 ≤ i := by omega
    rw [if_pos h₁,if_pos h₂,if_neg hi',h _ h₁,h _ (by omega : i-1 < 2*b)]
    rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with hh|hh <;> simp [hh]

theorem mergeGrid_exact (k : ℕ) (x y : ℕ → α) (h : ∀ i, i < 2*width k → x i = y i)
    (i : ℕ) (hi : i < 2*width k) :
    mergeGrid k 1 x i = (merger k).run y i := by
  induction k generalizing x y i with
  | zero =>
    rw [width] at hi
    interval_cases i <;> simp [merger,Net.run,mergeGrid,compareLayer,lookRight,lookLeft,toRight,
      toLeft,h 0 (by decide),h 1 (by decide)]
  | succ k ih =>
    rw [mergeGrid,mul_one,merger]
    change _ = lastLayer (width (k+1)) ((Net.lanes (merger k) (merger k)).run y) i
    have hh : 0 < width k := by rw [width_pow];positivity
    refine last_stage (width (k+1)) (by rw [width];omega) ?_ i hi
    intro j hj
    rw [width] at hj h
    rw [Net.run]
    split
    · rename_i he
      have hh := mergeGrid_lane k 1 0 (by decide) x (j/2)
      rw [show 2*(j/2)+0=j by omega] at hh
      rw [hh]
      exact ih _ _ (fun a ha => h _ (by omega)) _ (by omega)
    · rename_i he
      have hh := mergeGrid_lane k 1 1 (by decide) x (j/2)
      rw [show 2*(j/2)+1=j by omega] at hh
      rw [hh]
      exact ih _ _ (fun a ha => h _ (by omega)) _ (by omega)

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Order
section

/-! # Coherent interleaving of the physical walk, sample register and arbitrary joint data -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open Control (flat pack pack_left pack_right pack_nest nest)
open GridFlagAux (turn pack_turn)
open ShuffleLift (slot slot_ket)
open PulseRoutePlace (transport_ket)
open NandCompiler (ket zeros expand)
variable {a b w m N M : ℕ}

def reorder (L : Layout N b a) (R : Layout M n m) (e : Fin b ≃ Fin n) (f : Fin a ≃ Fin m) :=
  L.symm.trans ((Equiv.sumCongr e f).trans R)

theorem reorder_bits (L : Layout N b a) (R : Layout M n m) (e : Fin b ≃ Fin n) (f : Fin a ≃ Fin m)
    (x : Bits b) (y : Bits a) :
    pack L y x ∘ (reorder L R e f).symm = pack R (y ∘ f.symm) (x ∘ e.symm) := by
  funext i
  obtain ⟨i,rfl⟩ := R.surjective i
  cases i with
  | inl i =>
    have h : (reorder L R e f).symm (R (.inl i)) = L (.inl (e.symm i)) := by
      simp [reorder]
    rw [Function.comp_apply,h,pack_left,pack_left]
    rfl
  | inr i =>
    have h : (reorder L R e f).symm (R (.inr i)) = L (.inr (f.symm i)) := by
      simp [reorder]
    rw [Function.comp_apply,h,pack_right,pack_right]
    rfl

def exchanges (a w : ℕ) := (flat a w).symm.trans (turn (flat w a))

theorem exchange_bits (u : Bits a) (v : Bits w) :
    pack (flat a w) v u ∘ (exchanges a w).symm = pack (flat w a) u v := by
  rw [← pack_turn (flat w a)]
  funext i
  obtain ⟨i,rfl⟩ := (turn (flat w a)).surjective i
  simp only [Function.comp_apply,exchanges,Equiv.symm_trans_apply,Equiv.symm_apply_apply,
    Equiv.symm_symm]
  cases i with
  | inl i => rw [pack_left,pack_left]
  | inr i => rw [pack_right,pack_right]

def order (e : Fin b ≃ Fin m) (a w : ℕ) : Fin (b+a+w) ≃ Fin (a+(w+m)) :=
  reorder (nest (flat (b+a) w) (flat b a))
    (nest (turn (flat a (w+m))) (turn (flat w m))) e (exchanges a w)

theorem ordered_bits (e : Fin b ≃ Fin m) (u : Bits a) (v : Bits w) (x : Bits b) :
    pack (flat (b+a) w) v (pack (flat b a) u x) ∘ (order e a w).symm =
      pack (turn (flat a (w+m))) u (pack (turn (flat w m)) v (x ∘ e.symm)) := by
  rw [← pack_nest,order,reorder_bits,exchange_bits,pack_nest]

theorem ordered_state (e : Fin b ≃ Fin m) (u : Bits a) (v : Bits w) (x : Space b) :
    PulseRoutePlace.transport (order e a w)
      (slot (flat (b+a) w) v (slot (flat b a) u x)) =
    slot (turn (flat a (w+m))) u (slot (turn (flat w m)) v (PulseRoutePlace.transport e x)) := by
  rw [← expand x]
  simp only [map_sum,map_smul,slot_ket,transport_ket,ordered_bits]

theorem prepend_zero (w : ℕ) (x : Space m) :
    withSeed (ket (zeros w)) x = slot (turn (flat w m)) (zeros w) x := by
  simp [withSeed,NandCompiler.ket]

theorem joined_blank (κ : ℕ) (dual : Bool) (dist : Haar.Design (g*r))
    (e : g*r = 2^b) (key : Fin dist.n → Bits a) (v : States k l g r) :
    PulseRoutePlace.transport (order (pairWire k l e) a (gridBits g r κ))
      (clean _ (gridBits g r κ) (packets e key (seededData dual dist v))) =
      PulseCompact.join key (blank κ k l g r dual dist v) := by
  simp only [packets,register,PulseCompact.join,TensorCall.controlled,one_smul,map_sum]
  apply sum_congr rfl
  intro z _
  change PulseRoutePlace.transport _ (slot (flat _ _) (zeros _) (slot (flat _ _) _ _)) =
    slot _ _ (withSeed (ket (zeros _)) _)
  rw [ordered_state,joint_transport,prepend_zero]

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Original Alphabet Grid Pad
section

/-! # Zero extension of every original letter in the standard bit encoding -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open GridTensorCore (Wires)
open GridTensor (array merge)
open Control (pack flat)
open NandCompiler (zeros)
open BinaryQFT (number)
variable {j s b : ℕ}

abbrev Words (k l j : ℕ) := Word k j × Word l j
abbrev rawBits (k l j : ℕ) := width (Words k l j)

def rawWires (k l j : ℕ) :
    Wires (fun _ : Site k l => width (Fin j)) (rawBits k l j) :=
  (Equiv.sigmaEquivProd _ _).trans ((Equiv.sumProdDistrib _ _ _).trans
    ((Equiv.sumCongr (loc (Fin k) _) (loc (Fin l) _)).trans finSumFinEquiv))

theorem read_left (x : Words k l j) (i : Fin k) :
    GridTensorCore.read (rawWires k l j) (code x) (.inl i) = code (x.1 i) := by
  funext q
  change Fin.append (code x.1) (code x.2) (Fin.castAdd (width (Word l j))
    (loc (Fin k) _ (i,q))) = _
  rw [Fin.append_left,code_loc]

theorem read_right (x : Words k l j) (i : Fin l) :
    GridTensorCore.read (rawWires k l j) (code x) (.inr i) = code (x.2 i) := by
  funext q
  change Fin.append (code x.1) (code x.2) (Fin.natAdd (width (Word k j))
    (loc (Fin l) _ (i,q))) = _
  rw [Fin.append_right,code_loc]

abbrev extra (j b : ℕ) := b+1-width (Fin j)
abbrev zeroBitsCount (k l j b : ℕ) := width (Site k l → BitVec (extra j b))

theorem extra_eq (e : s = 2^b) (h : j ≤ s) : width (Fin j)+extra j b = b+1 :=
  Nat.add_sub_of_le ((show width (Fin j) ≤ b from
    Nat.clog_le_of_le_pow (h.trans_eq e)).trans (Nat.le_succ _))

def expandWires (k l : ℕ) (e : s = 2^b) (h : j ≤ s) :
    Fin (rawBits k l j + zeroBitsCount k l j b) ≃ Fin (dataSize k l b) :=
  (merge (rawWires k l j) (array (Site k l) (extra j b))).symm.trans
    ((Equiv.sigmaCongrRight (fun _ => finCongr (extra_eq e h))).trans (dataWires k l b))

theorem expand_read (e : s = 2^b) (h : j ≤ s)
    (x : Bits (rawBits k l j)) (i : Site k l) :
    GridTensorCore.read (dataWires k l b)
      (pack (flat _ _) (zeros _) x ∘ (expandWires k l e h).symm) i =
      pack (flat _ _) (zeros (extra j b)) (GridTensorCore.read (rawWires k l j) x i) ∘
        finCongr (extra_eq e h).symm := by
  let R := array (Site k l) (extra j b)
  let y := pack (flat _ _) (zeros (zeroBitsCount k l j b)) x
  have he : GridTensorCore.read (dataWires k l b) (y ∘ (expandWires k l e h).symm) i =
      GridTensorCore.read (merge (rawWires k l j) R) y i ∘ finCongr (extra_eq e h).symm := by
    funext q
    rw [GridTensorCore.read_at,Function.comp_apply,expandWires,Equiv.symm_trans_apply,
      Equiv.symm_trans_apply,Equiv.symm_apply_apply]
    rfl
  refine he.trans ?_
  unfold y
  rw [GridTensor.read_pack]
  rfl

theorem letter_expand (e : s = 2^b) (h : j ≤ s) (i : Fin j) :
    OriginalAlphabet.letterIndex e
      (pack (flat _ _) (zeros (extra j b)) (code i) ∘ finCongr (extra_eq e h).symm) =
        inside h i := by
  apply Fin.ext
  rw [number_letter,number_rename,MPSCoordinates.number_pair,FlagFourier.number_zero,
    number_fin,mul_zero,add_zero]
  change i.val = i.val + s*0
  omega

theorem expand_word (e : s = 2^b) (h : j ≤ s) (x : Words k l j) :
    pairIndex k l e (pack (flat _ _) (zeros _) (code x) ∘ (expandWires k l e h).symm) =
      pairWords k l (inside h) x := by
  apply Prod.ext
  · funext i
    rw [pairIndex_left,expand_read,read_left,letter_expand]
    rfl
  · funext i
    rw [pairIndex_right,expand_read,read_right,letter_expand]
    rfl

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Pulse Grid Chain Budget
section

/-! # Shared precision covering every coefficient, grid change and guarded group -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseGrid
open Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature PaddedPhysical
open Model (run Circuit)
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}
variable {y u : ℝ}

def quality (A a : ℝ) (c : ℕ) := A + c + (a+1) + 1

theorem quality_pos (hA : 0 < A) (ha : (power c:ℝ) ≤ a) : 0 < quality A a c := by
  unfold quality
  linarith [Nat.cast_nonneg (α:=ℝ) (power c),Nat.cast_nonneg (α:=ℝ) c]

theorem track_budget (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hh : h ≤ cap L c) (A : ℝ) :
    (h:ℝ) * (4*Real.exp (-(quality A a c*L)) + g*Real.exp (-(quality A a c*L))) ≤
      Real.exp (-A*L) := by
  have hs := (chosen_regime hL ha hD hg hr).2.1
  have hr' : 0 < r := by rw [hr,Moments.groupSize]; positivity
  have hg' : (g:ℝ) ≤ Real.exp ((a+1)*L) :=
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_right g hr')).trans hs
  have h₁ : 1 ≤ Real.exp ((a+1)*L) := by
    have h₀ : 0 ≤ a := (Nat.cast_nonneg (power c)).trans ha
    exact Real.one_le_exp_iff.mpr (by positivity)
  have h₅ : 5 ≤ Real.exp L := by
    linarith [Real.add_one_le_exp L,show (240:ℝ) ≤ L by exact_mod_cast hL]
  have hp : (h:ℝ) ≤ Real.exp ((c:ℝ)*L) := by
    rw [Real.exp_nat_mul]
    refine (Nat.cast_le.mpr hh).trans ?_
    rw [cap,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp L]) c
  have hg₁ : 4+(g:ℝ) ≤ Real.exp L * Real.exp ((a+1)*L) :=
    (show 4+(g:ℝ) ≤ 5*Real.exp ((a+1)*L) by linarith).trans
      (mul_le_mul_of_nonneg_right h₅ (Real.exp_pos _).le)
  rw [← add_mul]
  refine (mul_le_mul hp (mul_le_mul_of_nonneg_right hg₁ (Real.exp_pos _).le)
    (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1
  unfold quality
  ring

end FourierSchur.PulseGrid

end
end

-- Small Uniform Grid Sort
section

/-! # A flat, stage-indexed sorting schedule with exactly the action of the lookup network -/
set_option autoImplicit false
set_option maxHeartbeats 210000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open Primitives (width Net sorter merger lastLayer width_pow)
variable {α : Type*} [LinearOrder α]

def sortedGrid : ℕ → (ℕ → α) → ℕ → α
  | 0, x => x
  | k+1, x => mergeGrid k 1 (sortedGrid k x)

theorem sortedGrid_translate (k t : ℕ) (h : width k ∣ t) (x : ℕ → α) (i : ℕ) :
    sortedGrid k x (t+i) = sortedGrid k (fun j => x (t+j)) i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have hd : width k ∣ t := (show width k ∣ width (k+1) by rw [width]; exact dvd_mul_left _ _).trans h
    have he : 2*(width k*1) ∣ t := by rw [mul_one]; exact h
    rw [sortedGrid,sortedGrid,mergeGrid_translate _ _ _ he,funext (ih hd)]

theorem sortedGrid_exact (k : ℕ) (x : ℕ → α) (i : ℕ) (hi : i < width k) :
    sortedGrid k x i = (sorter k).run x i := by
  induction k generalizing x i with
  | zero => rfl
  | succ k ih =>
    rw [sortedGrid,sorter]
    change _ = (merger k).run ((Net.halves (sorter k) (sorter k)).run x) i
    refine mergeGrid_exact k _ _ ?_ i hi
    intro j hj
    rw [Net.run]
    split
    · rename_i he; exact ih x j he
    · rename_i he
      have hh : j - width k < width k := by omega
      have ht := sortedGrid_translate k (width k) dvd_rfl x (j-width k)
      rw [Nat.add_sub_of_le (by omega)] at ht
      exact ht.trans (ih _ _ hh)

def singleMerge (k d : ℕ) (x : ℕ → α) :=
  (List.range (k+1)).reverse.foldl
    (fun a j => compareLayer (width k*d) (width j*d) a) x

theorem singleMerge_eq (k d : ℕ) (x : ℕ → α) : singleMerge k d x = mergeGrid k d x := by
  induction k generalizing d with
  | zero => simp [singleMerge,mergeGrid,width]
  | succ k ih =>
    rw [singleMerge,List.range_succ_eq_map,List.reverse_cons,← List.map_reverse,List.foldl_append,
      List.foldl_map,List.foldl_cons,List.foldl_nil,mergeGrid,← ih,singleMerge]
    have he (j : ℕ) : 2*width j*d = width j*(2*d) := by ring
    simp only [width,one_mul,he]

def gridSort (k : ℕ) (x : ℕ → α) :=
  (List.range k).foldl (fun a j => singleMerge j 1 a) x

theorem gridSort_eq (k : ℕ) (x : ℕ → α) : gridSort k x = sortedGrid k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [gridSort,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,← gridSort,
      ih,singleMerge_eq,sortedGrid]

theorem gridSort_run (k : ℕ) (x : ℕ → α) (i : ℕ) (hi : i < width k) :
    gridSort k x i = (sorter k).run x i := by rw [gridSort_eq,sortedGrid_exact k x i hi]

theorem gridSort_ordered (k : ℕ) (x : ℕ → α) (i j : ℕ) (hi : i ≤ j) (hj : j < width k) :
    gridSort k x i ≤ gridSort k x j := by
  rw [gridSort_run k x i (hi.trans_lt hj),gridSort_run k x j hj]
  exact Primitives.sorter_ordered _ _ _ _ hi hj

theorem lookup_sort (m : ℕ) (x : ℕ → α) (i : ℕ) (hi : i < StableRouting.count m) :
    gridSort (SmallValid.bits m) x i = (StableRouting.network m).run x i :=
  gridSort_run _ _ _ hi

end FourierSchur.SmallUniform

end
end
