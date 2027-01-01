import FourierSchur.CollectiveSwaps.Outer
import FourierSchur.PulseCircuits.PrepareSample
import FourierSchur.PulseCircuits.VacuaSockets
import FourierSchur.PulseCircuits.PortIntro
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.ExteriorPowers.ExteriorDualWoven
import FourierSchur.PulseGeneration.RouteSwitchMass
import FourierSchur.AlphabetCircuits.Generators
import FourierSchur.CollectiveSwaps.RatioLarge
import FourierSchur.ExteriorPowers.ExteriorTintClock
import FourierSchur.PulseGeneration.Trace
import FourierSchur.PulseGeneration.PathAccept

-- Main Swap Seed
section

/-! A physical superposition of the retained Haar seeds, followed by
the segment and the inverse of exactly that preparation. -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7700
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1750
noncomputable section
namespace FourierSchur.MainSwap.Packet
open Model Control
open PulseSlot.Variable PulseSlot.Variable.Physical
open OriginalAlphabet.ActiveKeys (Stamp)
open OriginalAlphabet.RationalPair (library)
open OriginalAlphabet.VacuumGrid (target seedSize)
open HaarLoops (States)
open HaarFinalParam (bits)
open PaddedPhysical (countPower SetZero)
open NandCompiler (zeros join)
open PulseCompact (defect)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {K p w k l L D n m : ℕ} {a y δ : ℝ}

theorem blank_join (s n : ℕ) : join (zeros s) (zeros n) = zeros (s+n) :=
  GridFlagAux.pack_zero (flat s n)

abbrev keySize (L D p w : ℕ) (a : ℝ) :=
  Prepare.effort (p+w) (OriginalAlphabet.RationalPair.library.length L D a)

abbrev frameSize (L D K p w : ℕ) (a : ℝ) (m : ℕ) :=
  Masked.total K p w + (keySize L D p w a + m)

def install (n : ℕ) (ha : 0 < Prepare.seed (p+w) n)
    (dual : Bool) (U : Circuit (Masked.total K p w + (Prepare.effort (p+w) n + m))) :=
  OriginalAlphabet.Interlock.close (Prepare.loader K (p+w) n m ha dual) U

theorem install_length (n : ℕ) (ha : 0 < Prepare.seed (p+w) n)
    (dual : Bool) (U : Circuit (Masked.total K p w + (Prepare.effort (p+w) n + m))) :
    (install n ha dual U).length =
      2*(Prepare.seed (p+w) n + (K+K)*(23*Prepare.seed (p+w) n)) + U.length := by
  unfold install OriginalAlphabet.Interlock.close
  erw [List.length_append,List.length_append,dagger_cost]
  unfold Prepare.loader
  erw [Prepare.keep_count,Prepare.design_length]
  rw [two_mul,add_right_comm]
  rfl

variable (he : bits L countPower D = p+w)
    (e : 2^p * 2^w = 2^bits L countPower D) (hL : 240 ≤ L) (ha : 0 ≤ a)
    (dual : Bool) (c : Frame p w K k) (f : Frame p w K l)

theorem initialize_packet (v : States k l (2^p) (2^w)) (m : ℕ) :
    let G := Prepare.loader K (p+w) (OriginalAlphabet.RationalPair.library.length L D a) m (Prepare.positive he hL ha) dual
    let y := Masked.loaded K p w (registerPair c f v)
    run G (ReachPad (Nat.le_add_right _ (keySize L D p w a + m)) y) =
      Prepare.branched he e hL dual c f v a (zeros m) := by
  have h := Prepare.enter he e hL ha dual c f v (zeros m)
  dsimp only at h
  rw [blank_join] at h
  dsimp only
  rw [ReachPad_add]
  exact h

def Steps (y δ : ℝ) (U : Circuit (frameSize L D K p w a m)) :=
  ∀ (v : States k l (2^p) (2^w)), SetZero v →
    let J := fun z => Prepare.branched he e hL dual c f z a (zeros m)
    ‖run U (J v) - J (target k l (2^p) (2^w) dual y v)‖ ≤ δ*‖v‖

theorem rotate {U : Circuit (frameSize L D K p w a m)}
    (hs : Steps he e hL dual c f y δ U)
    (v : States k l (2^p) (2^w)) (hv : SetZero v) :
    let P := fun x => Masked.loaded K p w (registerPair c f x)
    let F := install (OriginalAlphabet.RationalPair.library.length L D a) (Prepare.positive he hL ha) dual U
    ‖defect F (Nat.le_add_right _ (keySize L D p w a + m))
      (P v) (P (target k l (2^p) (2^w) dual y v))‖ ≤ ‖v‖*δ := by
  intro P F
  let G := Prepare.loader K (p+w) (OriginalAlphabet.RationalPair.library.length L D a) m (Prepare.positive he hL ha) dual
  unfold defect F install OriginalAlphabet.Interlock.close
  erw [run_append,run_append,run_dagger,← LinearIsometryEquiv.norm_map (run G) (_-_),
    map_sub,LinearIsometryEquiv.apply_symm_apply]
  unfold G P
  erw [initialize_packet he e hL ha dual c f,initialize_packet he e hL ha dual c f]
  exact (hs v hv).trans_eq (mul_comm ..)

theorem enter_all {U : Circuit (frameSize L D K p w a m)}
    (hs : ∀ (i : Sectors p w K), Steps he e hL dual (Stamp.entry i) (Stamp.exitWord i) y δ U) :
    Uses (install (OriginalAlphabet.RationalPair.library.length L D a) (Prepare.positive he hL ha) dual U)
      (Nat.le_add_right _ (keySize L D p w a + m)) dual y δ := by
  intro i v hv
  exact rotate he e hL ha dual _ _ (hs i) v hv

include he hL ha in
theorem frame_spare (K m : ℕ) :
    Masked.total K p w + 1 ≤ frameSize L D K p w a m := by
  have hp := Prepare.positive he hL ha
  unfold frameSize keySize Prepare.effort
  omega

end FourierSchur.MainSwap.Packet

end
end

-- Recursive Compiler Market Seed
section

/-! Use a qualified name to preserve the draft target despite the Lean keyword. -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7700
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1750
noncomputable section
namespace FourierSchur.MainSwap
open Packet
open Model Control
open PulseSlot.Variable PulseSlot.Variable.Physical
open OriginalAlphabet.ActiveKeys (Stamp)
open OriginalAlphabet.RationalPair (library)
open OriginalAlphabet.VacuumGrid (target seedSize)
open HaarLoops (States)
open HaarFinalParam (bits)
open PaddedPhysical (countPower SetZero)
open NandCompiler (zeros join)
open PulseCompact (defect)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {K p w k l L D n m : ℕ} {a y δ : ℝ}

variable (he : bits L countPower D = p+w)
    (e : 2^p * 2^w = 2^bits L countPower D) (hL : 240 ≤ L) (ha : 0 ≤ a)
    (dual : Bool) (c : Frame p w K k) (f : Frame p w K l)

theorem Packet.initialize (v : States k l (2^p) (2^w)) (m : ℕ) :
    let G := Prepare.loader K (p+w) (OriginalAlphabet.RationalPair.library.length L D a) m (Prepare.positive he hL ha) dual
    let y := Masked.loaded K p w (registerPair c f v)
    run G (ReachPad (Nat.le_add_right _ (keySize L D p w a + m)) y) =
      Prepare.branched he e hL dual c f v a (zeros m) :=
  Packet.initialize_packet he e hL ha dual c f v m

end FourierSchur.MainSwap

end
end

-- Main Swap Slot
section

/-! The compact swap backend and the reduction share the physical order
of time, sign, left mask, right mask and letters. A relabeling is used
only for the parallel abstract Compiles certificate. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap
open Model QueryPhysical
open PulseSlot.Variable.Physical.Query.Wire
open InteractionLayerNext (Slot)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {lib : Library} {v : Σ n, Circuit n} {p K j D G : ℕ} {δ : ℝ}

def Ticket (lib : Library) (v : Σ n, Circuit n) (p K j D G : ℕ) (δ : ℝ) :=
  v.1 ≤ K*G ∧
  (∃ g ≤ K*G, ∃ l, Billed lib v.2 g l ∧ Billed lib (dagger v.2) g l ∧
    squares l ≤ K*G ∧ ∀ b ∈ l, (b:ℝ) ≤ max 1 ((K:ℝ)/D)*G) ∧
  nativeWorks v.2 p K j D δ

theorem Ticket.slot (h : Ticket lib v p K j D G δ) :
    Slot v lib p K j D G δ := by
  obtain ⟨hw,hb,hn,ha⟩ := h
  refine ⟨hw,hb,hn,?_⟩
  intro x hx
  exact ha _ _ (nativeStep_iff.mpr ⟨x,hx,rfl,rfl⟩)

theorem ticket_iff : Ticket lib v p K j D G δ ↔ Slot v lib p K j D G δ := by
  refine ⟨Ticket.slot,?_⟩
  rintro ⟨hw,hb,hn,ha⟩
  refine ⟨hw,hb,hn,?_⟩
  intro x y h
  obtain ⟨u,hu,rfl,rfl⟩ := nativeStep_iff.mp h
  exact ha u hu

theorem Ticket.compiles (h : Ticket lib v p K j D G δ)
    (hc : closesUnderWires lib) :
    Compiles lib (digitalStep p K j D) (K*G) (max 1 ((K:ℝ)/D)*G) δ := by
  obtain ⟨hw,⟨_,hg,_,hf,_,hs,hm⟩,ha⟩ := h
  exact ha.compiles hf hc ((Nat.sub_le ..).trans hw) hg hs hm le_rfl

theorem slot_compiles (h : Slot v lib p K j D G δ) (hc : closesUnderWires lib) :
    Compiles lib (digitalStep p K j D) (K*G) (max 1 ((K:ℝ)/D)*G) δ :=
  (ticket_iff.mpr h).compiles hc

end FourierSchur.MainSwap

end
end

-- Exterior Tint Field
section

/-! Joint restriction to the active letters and a single active
exterior group. The restrictions are linear on arbitrary joint
superpositions and commute with the Hamiltonian entries. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops HaarTrace Collective
open Tableaux (Word)
open ExteriorPulse (Row Slot)
open ExteriorHaar (W Register localData localField standardData standardHamilton)
open ExteriorTint.Masked (groupWord group_at)
open OriginalAlphabet (fullEntries fullHamiltonian)
open Finset (sum_congr sum_comm)
open WordCasimir (vec E)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {k l r g n m d : ℕ}
open DigitalPulse (unitMatrix)
open ExteriorHaar (lettersByGroup)

abbrev Block (m r : ℕ) := HaarPair.Joint m (r*r) (r+r)

def slice (q : Bool) (a : Fin g) (x : Register g r) (T : Data k l g r m) :
    W k l g r →L[ℂ] Block m r :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun v => WithLp.toLp 2 (fun z => T (v (setWord x q a z.2)) z.1)
       map_add' := by
         intro u v
         apply PiLp.ext
         intro z
         simp [map_add]
       map_smul' := by
         intro c v
         apply PiLp.ext
         intro z
         simp [map_smul] } : W k l g r →ₗ[ℂ] Block m r)

theorem slice_at (q : Bool) (a : Fin g) (x : Register g r) (T : Data k l g r m)
    (v : W k l g r) (y : Word m (r+r)) (b : Field r) :
    slice q a x T v (y,b) = T (v (setWord x q a b)) y := rfl

theorem field_entry (v : Block m r) (y : Word m (r+r)) (b : Field r) (i j : Fin (r+r)) :
    fullEntries m (r*r) (r+r) true i j v (y,b) =
      ∑ s, if b s = i then v (y,Function.update b s j) else 0 := by
  change vec (r*r) (r+r) (E (r*r) i j (HaarPair.second y v)) b = _
  rw [E,Collective.units,LinearMap.sum_apply,map_sum,Finset.sum_apply]
  simp only [SiteRestriction.site_coeff,HaarPair.read_second]

theorem data_entry (v : Block m r) (y : Word m (r+r)) (b : Field r) (i j : Fin (r+r)) :
    fullEntries m (r*r) (r+r) false i j v (y,b) =
      (unitMatrix m i j *ᵥ fun y => v (y,b)) y := by
  change vec m (r+r) (E m i j (HaarPair.first b v)) y = _
  rw [HaarPair.via_entry,HaarPair.read_first]
  rfl

theorem slice_field (q : Bool) (a : Fin g) (x : Register g r) (T : Data k l g r m)
    (i j : Row r) (v : W k l g r) :
    slice q a x T (localField k l r q a i j v) =
      fullEntries m (r*r) (r+r) true (finSumFinEquiv i) (finSumFinEquiv j) (slice q a x T v) := by
  apply PiLp.ext
  rintro ⟨y,b⟩
  rw [slice_at,field_entry,field_amplitude,map_sum,Finset.sum_apply]
  refine sum_congr rfl fun s _ => ?_
  split
  · rfl
  rw [map_zero,Pi.zero_apply]

theorem slice_data {a : Fin g} {w : Bool} {T : Data k l g r m} (h : Clause a w T)
    (q : Bool) (x : Register g r) (i j : Row r) (v : W k l g r) :
    slice q a x T (localData (standardData k l g r false w) a i j v) =
      fullEntries m (r*r) (r+r) false (finSumFinEquiv i) (finSumFinEquiv j) (slice q a x T v) := by
  apply PiLp.ext
  rintro ⟨y,b⟩
  rw [slice_at,data_entry,localData,standardData,ExteriorHaar.onData_apply,h]
  rfl

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Bridge
section

/-! The coproduct alphabet used by the alternating subword agrees
bit for bit with the product alphabet used by the grouping network.
No reordering of rows or of the two set labels is implicit. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops HaarTrace Collective
open Tableaux (Word)
open ExteriorPulse (Row Slot)
open ExteriorHaar (W Register localData localField standardData standardHamilton)
open ExteriorTint.Masked (groupWord group_at)
open OriginalAlphabet (fullEntries fullHamiltonian)
open Finset (sum_congr sum_comm)
open WordCasimir (vec E)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {k l r g n m d : ℕ}

open SiteWidth (Outside)
open PulseCompact (OutsideOnly)

def convertLetter (r : ℕ) : Fin (r+r) ≃ Fin (2*r) := finCongr (two_mul r).symm

theorem convert_left (i : Fin r) :
    convertLetter r (finSumFinEquiv (Sum.inl i)) = finProdFinEquiv (0,i) := by
  apply Fin.ext
  change i.val = i.val + r*0
  omega

theorem convert_right (i : Fin r) :
    convertLetter r (finSumFinEquiv (Sum.inr i)) = finProdFinEquiv (1,i) := by
  apply Fin.ext
  change r + i.val = i.val + r*1
  omega

theorem same_alphabet (a : Fin g) (u : Fin (r+r)) :
    PulseCompact.letters r a (convertLetter r u) = letters r a u := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m:=r) (n:=r)).surjective u
  rw [letters_apply]
  change HaarExpand.alphabet g r (PulseCoordinate.letter r a _) = _
  cases i with
  | inl i =>
    rw [convert_left]
    have e := finProdFinEquiv.symm_apply_apply ((0,i) : Fin 2 × Fin r)
    exact congrArg (fun s => HaarExpand.alphabet g r (s.1,a,s.2)) e
  | inr i =>
    rw [convert_right]
    have e := finProdFinEquiv.symm_apply_apply ((1,i) : Fin 2 × Fin r)
    exact congrArg (fun s => HaarExpand.alphabet g r (s.1,a,s.2)) e

theorem same_outside (a : Fin g) (s : Finset (Fin k)) (x : Outside s (2*(g*r))) :
    OutsideOnly (letters r a) s x ↔ OutsideOnly (PulseCompact.letters r a) s x := by
  simp only [OutsideOnly,in_group,PulseCompact.range_letters]

theorem same_insert (a : Fin g) (s : Finset (Fin k)) (x : Outside s (2*(g*r)))
    (u : Word s.card (r+r)) :
    PulseCompact.insert (letters r a) s x u =
    PulseCompact.insert (PulseCompact.letters r a) s x (convertLetter r ∘ u) := by
  unfold PulseCompact.insert
  have h : (PulseCompact.letters r a) ∘ (convertLetter r ∘ u) = letters r a ∘ u :=
    funext fun _ => same_alphabet _ _
  rw [h]

theorem sliceL_at (q : Bool) (a : Fin g) (z : Register g r)
    (s : Finset (Fin k)) (x : Outside s (2*(g*r))) (y : Word l (2*(g*r)))
    (v : W k l g r) (u : Word s.card (r+r)) (b : Field r) :
    slice q a z (takeL a s x y) v (u,b) =
      (v (setWord z q a b)).val
        (PulseCompact.insert (PulseCompact.letters r a) s x (convertLetter r ∘ u),y) := by
  rw [← same_insert]
  exact congrFun (HaarPair.read_first (v (setWord z q a b)).val y)
    (PulseCompact.insert (letters r a) s x u)

theorem sliceR_at (q : Bool) (a : Fin g) (z : Register g r)
    (s : Finset (Fin l)) (x : Outside s (2*(g*r))) (y : Word k (2*(g*r)))
    (v : W k l g r) (u : Word s.card (r+r)) (b : Field r) :
    slice q a z (takeR a s x y) v (u,b) =
      (v (setWord z q a b)).val
        (y,PulseCompact.insert (PulseCompact.letters r a) s x (convertLetter r ∘ u)) := by
  rw [← same_insert]
  exact congrFun (HaarPair.read_second (v (setWord z q a b)).val y)
    (PulseCompact.insert (letters r a) s x u)

open PulseSlot.Variable (Frame live_tracks)
open PulseSlot.Variable.Physical.Masked.Link (source group tagged)
open PulseRoute (packed Source)
variable {K p w : ℕ}

theorem masked_size (a : Fin (2^p)) (c : Frame p w K k) (u : Source p w k) :
    (packed (group true a) (source (c.fill u))).1.card = (packed a u).1.card := by
  rw [PulseSlot.Variable.Physical.Masked.Link.selected]
  cases c with
  | sites s z => exact (live_tracks s z u).size a

theorem masked_letter (a : Fin (2^p)) (c : Frame p w K k) (u : Source p w k)
    (i : Fin (packed (group true a) (source (c.fill u))).1.card)
    (j : Fin (packed a u).1.card) (he : i.val = j.val) :
    (packed (group true a) (source (c.fill u))).2.2 i = (packed a u).2.2 j := by
  have e := PulseSlot.Variable.Physical.Masked.Link.selected (c.fill u) a
  let z := Fin.cast (congrArg Finset.card e) i
  rw [PulseSlot.Variable.Physical.Masked.Link.same_letter (c.fill u) a i z rfl]
  cases c with
  | sites s y => exact (live_tracks s y u).letter a j z he.symm

theorem packed_masked (a : Fin (2^p)) (c : Frame p w K k) (s : Finset (Fin k))
    (x : Outside s (2*(2^p*2^w))) (hx : OutsideOnly (letters (2^w) a) s x)
    (u : Word s.card (2^w+2^w)) :
    let z := PulseCompact.insert (letters (2^w) a) s x u
    let t := packed (group true a) (source (c.fill z))
    t.1.card = s.card ∧ ∀ (i : Fin t.1.card) (j : Fin s.card), i.val = j.val →
      t.2.2 i = convertLetter (2^w) (u j) := by
  intro z t
  have hy := (same_outside a s x).mp hx
  let v : PulseCompact.Packed k (PulseCompact.letters (2^w) a) :=
    ⟨s,⟨x,hy⟩,convertLetter (2^w) ∘ u⟩
  have h : packed a z = v := by
    rw [packed,Equiv.symm_apply_eq]
    exact same_insert _ _ _ _
  have hl : (packed a z).1.card = s.card := congrArg (fun r => r.1.card) h
  refine ⟨(masked_size a c z).trans hl,?_⟩
  intro i j he
  rw [masked_letter a c z i (Fin.cast hl.symm j) he]
  generalize packed a z = r at h hl ⊢
  subst r
  rfl

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Hamilton
section

/-! The selected restriction intertwines each concrete group term
with the local fullHamiltonian, including its exact dual sign. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops HaarTrace Collective
open Tableaux (Word)
open ExteriorPulse (Row Slot)
open ExteriorHaar (W Register localData localField standardData standardHamilton)
open ExteriorTint.Masked (groupWord group_at)
open OriginalAlphabet (fullEntries fullHamiltonian)
open Finset (sum_congr sum_comm)
open WordCasimir (vec E)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {k l r g n m d : ℕ}

variable {a : Fin g} {w : Bool} {T : Data k l g r m}

theorem slice_swap (h : Clause a w T) (q : Bool) (x : Register g r) (v : W k l g r) :
    slice q a x T (swapSum (localData (standardData k l g r false w) a)
      (localField k l r q a) v) =
    fullHamiltonian m (r*r) (r+r) false (slice q a x T v) := by
  change _ = swapSum (fullEntries m (r*r) (r+r) false)
    (fullEntries m (r*r) (r+r) true) (slice q a x T v)
  simp only [swapSum,LinearMap.sum_apply,_root_.sum_apply,Module.End.mul_apply,
    mul_apply_eq_comp,map_sum]
  conv_rhs => rw [← Equiv.sum_comp (finSumFinEquiv (m:=r) (n:=r))]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (finSumFinEquiv (m:=r) (n:=r))]
  refine sum_congr rfl fun j _ => ?_
  rw [slice_data h,slice_field]

theorem slice_contract (h : Clause a w T) (q : Bool) (x : Register g r) (v : W k l g r) :
    slice q a x T (contractSum (localData (standardData k l g r false w) a)
      (localField k l r q a) v) =
    fullHamiltonian m (r*r) (r+r) true (slice q a x T v) := by
  change _ = contractSum (fullEntries m (r*r) (r+r) false)
    (fullEntries m (r*r) (r+r) true) (slice q a x T v)
  simp only [contractSum,LinearMap.sum_apply,_root_.sum_apply,Module.End.mul_apply,
    mul_apply_eq_comp,map_sum]
  conv_rhs => rw [← Equiv.sum_comp (finSumFinEquiv (m:=r) (n:=r))]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (finSumFinEquiv (m:=r) (n:=r))]
  refine sum_congr rfl fun j _ => ?_
  rw [slice_data h,slice_field]

theorem slice_generator (h : Clause a w T) (q : Bool) (x : Register g r)
    (d : Bool) (v : W k l g r) (t : ℝ) :
    ((((-(ExteriorDual.signedTime (w && d) t) / (r:ℝ) : ℝ) : ℂ) * Complex.I) •
      fullHamiltonian m (r*r) (r+r) (w && d)) (slice q a x T v) =
      slice q a x T (((((-t:ℝ) : ℂ) * Complex.I) • standardHamilton k l r d w q a) v) := by
  rw [ExteriorHaar.standard_form]
  cases e : w && d
  · change _ = slice q a x T ((((-t:ℝ) : ℂ) * Complex.I) • ((r:ℂ)⁻¹ •
      swapSum (localData (standardData k l g r false w) a) (localField k l r q a) v))
    rw [_root_.smul_apply,map_smul,map_smul,slice_swap h,smul_smul]
    congr 1
    simp only [ExteriorDual.signedTime,Bool.false_eq_true,if_false]
    push_cast
    ring
  change _ = slice q a x T ((((-t:ℝ) : ℂ) * Complex.I) • (-(r:ℂ)⁻¹ •
      contractSum (localData (standardData k l g r false w) a) (localField k l r q a) v))
  rw [_root_.smul_apply,map_smul,map_smul,slice_contract h,smul_smul]
  congr 1
  simp only [ExteriorDual.signedTime,if_true]
  push_cast
  ring

theorem slice_phase (h : Clause a w T) (q : Bool) (x : Register g r)
    (d : Bool) (v : W k l g r) (t : ℝ) :
    slice q a x T (ExteriorFlow.phase (standardHamilton k l r d w q a) (-t) v) =
    QueryPrecision.evolution (fullHamiltonian m (r*r) (r+r) (w && d)) r
      (ExteriorDual.signedTime (w && d) t) (slice q a x T v) := by
  unfold ExteriorFlow.phase QueryPrecision.evolution ModeDecomposition.rotation
  exact (OriginalAlphabet.exp_intertwine (E:=W k l g r) (F:=Block m r) (slice q a x T) _ _
    (fun y => slice_generator h q x d y t) v).symm

theorem slice_woven (h : Clause a w T) (q : Bool) (x : Register g r)
    (d : Bool) (v : W k l g r) (t : ℝ) (f : ExteriorDual.Vector m r)
    (hf : slice q a x T v = ExteriorDual.woven m r f) :
    slice q a x T (ExteriorFlow.phase (standardHamilton k l r d w q a) (-t) v) =
    ExteriorDual.woven m r (ExteriorDual.pulse m r (w && d) t f) := by
  rw [slice_phase h,hf,ExteriorDual.word_evolution]

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Mass
section

/-! Exact Parseval identity for the local degrees of freedom. Each
inactive exterior group and residual data word occurs exactly once. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops HaarTrace Collective
open Tableaux (Word)
open ExteriorPulse (Row Slot)
open ExteriorHaar (W Register localData localField standardData standardHamilton)
open ExteriorTint.Masked (groupWord group_at)
open OriginalAlphabet (fullEntries fullHamiltonian)
open Finset (sum_congr sum_comm)
open WordCasimir (vec E)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {k l r g n m d : ℕ}

open PulseCompact (Spectators split_sum)
open SiteWidth (Outside)

theorem group_replace (q : Bool) (a : Fin g) (x : Register g r) (b : Field r) :
    groupWord (setWord x q a b) q a = b := by
  funext z
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m:=r) (n:=r)).surjective z
  rw [group_at,setWord_get,Equiv.apply_symm_apply]

theorem replace_twice (q : Bool) (a : Fin g) (x : Register g r) (b c : Field r) :
    setWord (setWord x q a b) q a c = setWord x q a c := by
  refine Prod.ext rfl ?_
  funext i
  simp only [setWord]
  split <;> rfl

def emptyField (r : ℕ) : Field r := fun i =>
  Fin.castAdd r ((finProdFinEquiv (m:=r) (n:=r)).symm i).1

abbrev Others (q : Bool) (a : Fin g) (r : ℕ) :=
  {x : Register g r // setWord x q a (emptyField r) = x}

def fieldView (q : Bool) (a : Fin g) (r : ℕ) : Others q a r × Field r ≃ Register g r where
  toFun z := setWord z.1.val q a z.2
  invFun x := (⟨setWord x q a (emptyField r),replace_twice _ _ _ _ _⟩,groupWord x q a)
  left_inv z := Prod.ext (Subtype.ext ((replace_twice _ _ _ _ _).trans z.1.property))
    (group_replace _ _ _ _)
  right_inv x := (replace_twice _ _ _ _ _).trans (setWord_self _ _ _)

theorem slice_mass (q : Bool) (a : Fin g) (z : Register g r)
    (T : Data k l g r m) (v : W k l g r) :
    ‖slice q a z T v‖^2 = ∑ b, ∑ w, ‖T (v (setWord z q a b)) w‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type_right]
  rfl

theorem split_fields (q : Bool) (a : Fin g) (v : W k l g r) :
    ‖v‖^2 = ∑ z : Others q a r, ∑ b, ‖v (setWord z.val q a b)‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,← Equiv.sum_comp (fieldView q a r),Fintype.sum_prod_type]
  rfl

theorem takeL_mass (a : Fin g) (v : States k l g r) :
    ‖v‖^2 = ∑ y : Word l (2*(g*r)), ∑ s : Finset (Fin k),
      ∑ x : Spectators (letters r a) s, ∑ w, ‖takeL a s x.val y v w‖^2 := by
  change ‖v.val‖^2 = _
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type_right]
  refine sum_congr rfl fun y _ => ?_
  rw [split_sum (letters r a)]
  refine sum_congr rfl fun s _ => sum_congr rfl fun x _ => sum_congr rfl fun w _ => ?_
  have he : takeL a s x.val y v w = v.val (PulseCompact.insert (letters r a) s x.val w,y) :=
    congrFun (HaarPair.read_first v.val y) _
  rw [he]

theorem sliceL_mass (q : Bool) (a : Fin g) (v : W k l g r) :
    ‖v‖^2 = ∑ z : Others q a r, ∑ y : Word l (2*(g*r)), ∑ s : Finset (Fin k),
      ∑ x : Spectators (letters r a) s, ‖slice q a z.val (takeL a s x.val y) v‖^2 := by
  rw [split_fields q a]
  refine sum_congr rfl fun z _ => ?_
  simp only [takeL_mass a,slice_mass]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]

theorem takeR_mass (a : Fin g) (v : States k l g r) :
    ‖v‖^2 = ∑ y : Word k (2*(g*r)), ∑ s : Finset (Fin l),
      ∑ x : Spectators (letters r a) s, ∑ w, ‖takeR a s x.val y v w‖^2 := by
  change ‖v.val‖^2 = _
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [split_sum (letters r a)]
  refine sum_congr rfl fun s _ => sum_congr rfl fun x _ => sum_congr rfl fun w _ => ?_
  have he : takeR a s x.val y v w = v.val (y,PulseCompact.insert (letters r a) s x.val w) :=
    congrFun (HaarPair.read_second v.val y) _
  rw [he]

theorem sliceR_mass (q : Bool) (a : Fin g) (v : W k l g r) :
    ‖v‖^2 = ∑ z : Others q a r, ∑ y : Word k (2*(g*r)), ∑ s : Finset (Fin l),
      ∑ x : Spectators (letters r a) s, ‖slice q a z.val (takeR a s x.val y) v‖^2 := by
  rw [split_fields q a]
  refine sum_congr rfl fun z _ => ?_
  simp only [takeR_mass a,slice_mass]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Carry
section

/-! The joint word permutation commutes with every data operator
and with the collective matrix units of every group. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops HaarTrace Collective
open Tableaux (Word)
open ExteriorPulse (Row Slot)
open ExteriorHaar (W Register localData localField standardData standardHamilton)
open ExteriorTint.Masked (groupWord group_at)
open OriginalAlphabet (fullEntries fullHamiltonian)
open Finset (sum_congr sum_comm)
open WordCasimir (vec E)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {k l r g n m d : ℕ}
open ExteriorPulse (Order fill sgn weight)
open ExteriorHaar (initial)
open scoped BigOperators
variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]
open ExteriorHaar (route unroute onData onData_apply)
open HaarTrace (Op)

def carry (k l : ℕ) (σ : Order (Bool × Fin g) r) : W k l g r →L[ℂ] W k l g r :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun v => WithLp.toLp 2 (v.ofLp ∘ reindex σ)
       map_add' := by intro u v; rfl
       map_smul' := by intro c v; rfl } : W k l g r →ₗ[ℂ] W k l g r)

theorem carry_at (σ : Order (Bool × Fin g) r) (v : W k l g r) (z : Register g r) :
    carry k l σ v z = v (reindex σ z) := rfl

theorem carry_iff (v : W k l g r) :
    Alternating v ↔ ∀ σ, carry k l σ v = parity σ • v := by
  constructor
  · exact fun h σ => PiLp.ext (h σ)
  intro h σ z
  rw [← carry_at,h,PiLp.smul_apply]

theorem carry_data (σ : Order (Bool × Fin g) r) (v : W k l g r) (D : Op (States k l g r)) :
    onData (Register g r) (States k l g r) D (carry k l σ v) =
      carry k l σ (onData (Register g r) (States k l g r) D v) := by
  apply PiLp.ext
  intro z
  rw [onData_apply,carry_at,carry_at,onData_apply]

theorem carry_field (σ : Order (Bool × Fin g) r) (v : W k l g r) (q : Bool) (a : Fin g)
    (i j : Row r) :
    localField k l r q a i j (carry k l σ v) = carry k l σ (localField k l r q a i j v) := by
  apply PiLp.ext
  intro z
  rw [carry_at]
  simp only [localField,ExteriorHaar.sectorUnits,ExteriorPulse.unit,map_sum,
    LinearMap.sum_apply,WithLp.ofLp_sum,Finset.sum_apply,site_amplitude]
  refine sum_congr rfl fun c _ => ?_
  rw [← Equiv.sum_comp (σ ((q,a),c)).symm]
  refine sum_congr rfl fun s _ => ?_
  have h := reindex_change σ z (((q,a),c),s) j
  change (if i = z.2 (siteMap σ (((q,a),c),s)) then
    carry k l σ v (z.1,Function.update z.2 (siteMap σ (((q,a),c),s)) j) else 0) = _
  rw [carry_at,h]
  rfl

theorem carry_hamilton (σ : Order (Bool × Fin g) r) (v : W k l g r) (q d w : Bool) (a : Fin g) :
    standardHamilton k l r d w q a (carry k l σ v) =
      carry k l σ (standardHamilton k l r d w q a v) := by
  change ExteriorHaar.groupTerm (standardData k l g r d w) q a (carry k l σ v) =
    carry k l σ (ExteriorHaar.groupTerm (standardData k l g r d w) q a v)
  simp only [ExteriorHaar.groupTerm,swapSum,localData,standardData,LinearMap.smul_apply,
    LinearMap.sum_apply,Module.End.mul_apply,map_smul,map_sum,carry_field,carry_data]

theorem Alternating.standard {v : W k l g r} (h : Alternating v) (q d w : Bool)
    (a : Fin g) (t : ℝ) :
    Alternating (ExteriorFlow.phase (standardHamilton k l r d w q a) t v) := by
  have aux {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (T P : Op E) (z b : ℂ) (x : E)
      (ht : ∀ y, T (P y) = P (T y)) (hx : P x = b • x) :
      P (NormedSpace.exp (z • T) x) = b • NormedSpace.exp (z • T) x := by
    have he : ∀ y, (z • T) (P y) = P ((z • T) y) := by
      intro y
      rw [_root_.smul_apply,_root_.smul_apply,map_smul,ht]
    rw [← OriginalAlphabet.exp_intertwine P _ _ he,hx,map_smul]
  apply (carry_iff (k:=k) (l:=l) (g:=g) (r:=r) _).2
  intro σ
  exact aux (E:=W k l g r) (standardHamilton k l r d w q a) (carry k l σ)
    ((t:ℂ)*Complex.I) (parity σ) v (fun y => carry_hamilton σ y q d w a)
    ((carry_iff v).mp h σ)

theorem Alternating.basis {v : W k l g r} (h : Alternating v) (p : HaarPulse.Pulse g r) :
    Alternating (route k l p v) := by
  intro σ z
  rw [ExteriorHaar.route_at,ExteriorHaar.route_at,h,map_smul]

theorem Alternating.back {v : W k l g r} (h : Alternating v) (p : HaarPulse.Pulse g r) :
    Alternating (unroute k l p v) := by
  intro σ z
  rw [ExteriorHaar.unroute_at,ExteriorHaar.unroute_at,h,map_smul]

theorem Alternating.groups {v : W k l g r} (h : Alternating v) (d : Bool)
    (u : ExteriorFlow.Choice) (L : List (Fin g)) (t : ℝ) :
    Alternating (ExteriorHaar.rawGroups k l r d u L t v) := by
  induction L with
  | nil => exact h
  | cons γ L ih => exact Alternating.standard ih u.2.1 d u.1 γ (-t)

theorem Alternating.pulse {v : W k l g r} (h : Alternating v) (hg : ∃ b : ℕ, g = 2^b)
    (d : Bool) (u : ExteriorFlow.Choice) (t : ℝ) :
    Alternating (ExteriorTint.Masked.pulse hg d u t v) := by
  have he := ExteriorHaar.concrete_phase hg d u (List.finRange g)
    (List.nodup_finRange g) (fun i => List.mem_finRange i) t v
  unfold ExteriorTint.Masked.pulse
  rw [← he]
  exact ((h.basis _).groups _ _ _ _).back _

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Machine Wrap
section

/-! The exact location of every recursive call is preserved when
adding the basis change, address conversion and uncomputation. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint.Masked
open Model Model.Generation Control GridFlagAux HaarLoops
open NandCompiler (ket join)
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open PulseSlot.Variable PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {K : ℕ} {N P W S : ℕ → ℕ} {D E : ℕ → Bool} {V : ℕ → Choice}
open ShuffleLift (slot slot_ket slot_run slot_block)
open ExteriorHaar (Register route unroute route_at unroute_at rawGroups concrete_phase)
open SmallUniform (digitInput)
open HaarTail (routeBasis)
open PulseSlot.Variable.Physical.Masked.Link (entered)
open ExteriorFlow (phase install)
open scoped InnerProductSpace
variable {a b m u : ℕ}
open DigitalPulse.Edge.Guard (Trace primitive inverted unmarked)

theorem wrap_trace (d : Bool) (v : Choice) {C : Circuit (span a K p w n)}
    {T : Circuit m} (h : Trace T C u) : Trace T (wrap a K p w n d v C) u := by
  have h₁ := primitive T (start a K p w n d v)
  have h₂ := primitive T (dagger (start a K p w n d v))
  simpa only [wrap,Nat.zero_add,Nat.add_zero] using (h₁.join h).join h₂

theorem wrap_bill (d : Bool) (v : Choice) {C : Circuit (span a K p w n)}
    {T : Circuit m} (h : Trace T C u) (hc : C.length ≤ b + u*T.length) :
    let R := wrap a K p w n d v C
    Trace T R u ∧ Trace (dagger T) (dagger R) u ∧
    ∃ i ≤ b+2*K*(p+41), R.length = i + u*T.length ∧ (dagger R).length = i + u*T.length := by
  intro R
  have ht := wrap_trace d v h
  have hr : R.length ≤ b+2*K*(p+41)+u*T.length := by
    refine (wrap_bound a K p w n d v C).trans ?_
    omega
  obtain ⟨i,hi,he⟩ := unmarked ht hr
  exact ⟨ht,inverted ht,i,hi,he,(dagger_cost R).trans he⟩

end FourierSchur.ExteriorTint.Masked

end
end

-- Exterior Tint Stay
section

/-! Changing a local word leaves the complete table of group addresses
and all the other payloads unchanged, including the unused slots. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Tableaux (Word)
open ExteriorHaar (Register)
open ExteriorTint.Masked (groupWord group_at)
open SiteWidth (Outside)
open PulseSlot.Variable (Frame occupied live live_at)
open PulseSlot.Variable.Physical.Masked.Link (source group mask_source same_site item)
open PulseRoute (packed Source mask outer outer_letters packed_at packed_mem)
open scoped Classical
variable {k l r g K p w : ℕ}

/-- A change entirely within one group of a fixed routing sector. -/
structure Stay (a : Fin (2^p)) (x y : Source p w k) : Prop where
  masks : mask x = mask y
  letters : ∀ i, mask x i ≠ a → x i = y i

theorem stay_insert (a : Fin (2^p)) (s : Finset (Fin k))
    (x : Outside s (2*(2^p*2^w))) (u v : Word s.card (2^w+2^w)) :
    Stay a (PulseCompact.insert (letters (2^w) a) s x u)
      (PulseCompact.insert (letters (2^w) a) s x v) := by
  have h (t : Word s.card (2^w+2^w)) (i : Fin k) (hi : i ∈ s) :
      mask (PulseCompact.insert (letters (2^w) a) s x t) i = a := by
    obtain ⟨j,hj⟩ := (s.orderIsoOfFin rfl).surjective ⟨i,hi⟩
    have he : (s.orderIsoOfFin rfl j).val = i := congrArg Subtype.val hj
    rw [mask,← he,PulseCompact.inside,← same_alphabet,outer_letters]
  constructor
  · funext i
    by_cases hi : i ∈ s
    · exact (h u i hi).trans (h v i hi).symm
    rw [mask,mask,PulseCompact.outside _ _ _ _ _ hi,PulseCompact.outside _ _ _ _ _ hi]
  intro i ha
  have hi : i ∉ s := fun e => ha (h u i e)
  rw [PulseCompact.outside _ _ _ _ _ hi,PulseCompact.outside _ _ _ _ _ hi]

variable {a : Fin (2^p)} {x y : Source p w k}

theorem Stay.frame (h : Stay a x y) (c : Frame p w K k) :
    Stay (group true a) (source (c.fill x)) (source (c.fill y)) := by
  cases c with
  | sites s z =>
    have hr (i : Fin K) : source (Frame.fill (Frame.sites s z) x) i =
        source (Frame.fill (Frame.sites s z) y) i ∨
        (mask (source (Frame.fill (Frame.sites s z) x)) i =
            mask (source (Frame.fill (Frame.sites s z) y)) i ∧
          mask (source (Frame.fill (Frame.sites s z) x)) i = group true a) := by
      by_cases hi : i ∈ occupied s
      · obtain ⟨j,hj⟩ := ((occupied s).orderIsoOfFin rfl).surjective ⟨i,hi⟩
        have he : ((occupied s).orderEmbOfFin rfl) j = i := congrArg Subtype.val hj
        have hx : live s z x i = x j := by rw [← he]; exact congrFun (live_at s z x) j
        have hy : live s z y i = y j := by rw [← he]; exact congrFun (live_at s z y) j
        by_cases ha : mask x j = a
        · right
          have hs : s i = true := (Finset.mem_filter.mp hi).2
          have hxy : outer (x j) = outer (y j) := congrFun h.masks j
          change outer (x j) = a at ha
          rw [mask_source,mask_source]
          simp only [Frame.fill,mask,hx,hy,hs,← hxy,ha,and_self]
        left
        simp only [source,Frame.fill,hx,hy,h.letters j ha]
      left
      simp only [source,Frame.fill,live,SiteWidth.wordEquiv,Equiv.coe_fn_symm_mk,dif_neg hi]
    constructor
    · funext i
      rcases hr i with h'|h'
      · exact congrArg outer h'
      exact h'.1
    intro i hi
    exact (hr i).resolve_right (fun e => hi e.2)

theorem stay_masked (a : Fin (2^p)) (c : Frame p w K k) (s : Finset (Fin k))
    (x : Outside s (2*(2^p*2^w))) (u v : Word s.card (2^w+2^w)) :
    Stay (group true a) (source (c.fill (PulseCompact.insert (letters (2^w) a) s x u)))
      (source (c.fill (PulseCompact.insert (letters (2^w) a) s x v))) :=
  (stay_insert a s x u v).frame c

theorem Stay.sites (h : Stay a x y) (c : Fin (2^p)) :
    (packed c x).1 = (packed c y).1 := by
  ext i
  rw [packed_mem,packed_mem,h.masks]

theorem Stay.other (h : Stay a x y) {c : Fin (2^p)} (hc : c ≠ a)
    (i : Fin (packed c x).1.card) (j : Fin (packed c y).1.card) (he : i.val = j.val) :
    (packed c x).2.2 i = (packed c y).2.2 j := by
  have h₁ := packed_at c x i
  have h₂ := packed_at c y j
  rw [← same_site (h.sites c) i j he] at h₂
  have hk := ((packed_mem c x _).mp ((packed c x).1.orderIsoOfFin rfl i).property)
  rw [h.letters _ (fun h' => hc (hk.symm.trans h'))] at h₁
  exact (PulseCompact.letters (2^w) c).injective (h₁.symm.trans h₂)

theorem stay_group (z : Register g r) {q d : Bool} {a c : Fin g}
    (h : (d,c) ≠ (q,a)) (b : Field r) :
    groupWord (setWord z q a b) d c = groupWord z d c := by
  funext i
  simp only [groupWord,setWord,h,if_false]

theorem active_group (z : Register g r) (q : Bool) (a : Fin g) (b : Field r) :
    groupWord (setWord z q a b) q a = b := by
  funext i
  obtain ⟨⟨j,k⟩,rfl⟩ := (finProdFinEquiv (m:=r) (n:=r)).surjective i
  rw [group_at,setWord_get,Equiv.apply_symm_apply]

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Fiber
section

/-! A common finite index for the two data orientations. An index
records precisely the untouched exterior slots, the other word and the
fixed letters outside the selected group. The active length is derived
from the index, including when the active word is empty. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops
open Tableaux (Word)
open ExteriorHaar (W Register)
open PulseCompact (Spectators)
open scoped Classical
attribute [local instance 9000] space_complete
variable {k l r g K : ℕ} {q w : Bool} {a : Fin g}

abbrev Fiber (k l r : ℕ) (q w : Bool) (a : Fin g) :=
  Others q a r × Word (if w then k else l) (2*(g*r)) ×
    Σ s : Finset (Fin (if w then l else k)), Spectators (letters r a) s

namespace Fiber

abbrev size (z : Fiber k l r q w a) := z.2.2.1.card

theorem size_le (z : Fiber k l r q w a) (hk : k ≤ K) (hl : l ≤ K) :
    size z ≤ K := by
  have ht := Finset.card_le_univ z.2.2.1
  rw [Fintype.card_fin] at ht
  exact ht.trans (by split <;> assumption)

def select (z : Fiber k l r q w a) : Data k l g r (size z) := by
  cases w
  · exact takeL a z.2.2.1 z.2.2.2.val z.2.1
  exact takeR a z.2.2.1 z.2.2.2.val z.2.1

theorem clause (z : Fiber k l r q w a) : Clause a w (select z) := by
  cases w
  · exact clauseL a z.2.2.1 z.2.2.2.val z.2.2.2.property z.2.1
  exact clauseR a z.2.2.1 z.2.2.2.val z.2.2.2.property z.2.1

def read (z : Fiber k l r q w a) : W k l g r →L[ℂ] Block (size z) r :=
  slice q a z.1.val (select z)

theorem mass (q w : Bool) (a : Fin g) (x : W k l g r) :
    ∑ z : Fiber k l r q w a, ‖read z x‖^2 = ‖x‖^2 := by
  simp only [Fiber,Fintype.sum_prod_type,Fintype.sum_sigma]
  cases w
  · exact (sliceL_mass q a x).symm
  exact (sliceR_mass q a x).symm

theorem defect {δ : ℝ} (x : W k l g r)
    {E : Type} [NormedAddCommGroup E] {D : Fiber k l r q w a → E}
    (h : ∀ z, ‖D z‖ ≤ δ * ‖read z x‖) :
    (∑ z, ‖D z‖^2) ≤ (δ*‖x‖)^2 := by
  rw [mul_pow,← mass q w a x,Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h z) 2

end Fiber
end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Routed
section

/-! A proper prefix need not be a complete permutation of the groups.
Even with repetition, its action is isometric and preserves parity. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops HaarTrace
open ExteriorHaar (W route routing rawGroups route_product route_preserves group_unitary)
open ExteriorFlow (Choice phase)
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
variable {k l g r : ℕ}

theorem route_norm (p : HaarPulse.Pulse g r) (x : W k l g r) :
    ‖route k l p x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),norm_sq_eq_re_inner (𝕜:=ℂ),route_preserves]

theorem routed_norm (hg : ∃ j : ℕ, g = 2^j) (d : Bool) (v : Choice) (G : List (Fin g))
    (t : ℝ) (x : W k l g r) :
    ‖rawGroups k l r d v G t (route k l (routing r hg d v) x)‖ = ‖x‖ := by
  let p := routing r hg d v
  let F := fun a : Fin g => phase
    (ExteriorHaar.groupHamilton k l p.dual p.which p.array p.change a) (-t)
  have hu : ∀ a, F a ∈ unitary (Op (W k l g r)) := fun a => group_unitary _ _ _ _ _ _ a t
  have he : ‖(G.map F).prod x‖ = ‖x‖ := by
    induction G with
    | nil => rfl
    | cons a G ih =>
      change ‖F a ((G.map F).prod x)‖ = ‖x‖
      rw [ContinuousLinearMap.norm_map_of_mem_unitary (hu a),ih]
  exact (congrArg norm (route_product p G t x)).trans ((route_norm p _).trans he)

theorem Alternating.sequence {x : W k l g r} (h : Alternating x)
    (hg : ∃ j : ℕ, g = 2^j) (d : Bool) (v : ℕ → Choice) (t : ℕ → ℝ) (n : ℕ) :
    Alternating (ExteriorFlow.run
      (fun i => (ExteriorFlow.install k l r hg d (v i)).hamilton) t x n) := by
  induction n with
  | zero => exact h
  | succ i ih => exact ih.pulse hg d (v i) (t i)

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Spill
section

/-! All retained wiring outside the active row is unchanged. This
includes the spill bits of every other row, whether overfull or not.
Conversely, the physical retained bits determine the full group mask. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open OriginalAlphabet
open PulseSparse (Requests)
open PulseRoute (Source mask tape bank spill no_spill overflow_spill packed bank_some)
open scoped Classical
variable {K p w m B : ℕ} {a : Fin (2^p)} {x y : Source p w K} {q : Requests p m}

def Total (q : Requests p m) := ∀ i, ∃ s, q s = some i

theorem Stay.spills (h : Stay a x y) (hu : PulseRoute.Unique q) (ht : Total q)
    (ha : (packed a x).1.card ≤ B) :
    spill B q x = spill B q y := by
  funext i
  obtain ⟨s,hs⟩ := ht (mask x i)
  have hs' : q s = some (mask y i) := by rw [← h.masks]; exact hs
  have hc : (packed (mask x i) x).1.card = (packed (mask y i) y).1.card := by
    rw [h.sites,h.masks]
  by_cases he : (packed (mask x i) x).1.card ≤ B
  · rw [no_spill q hu x s i hs he,no_spill q hu y s i hs' (hc ▸ he)]
  have hi : mask x i ≠ a := by
    intro e
    apply he
    rw [e]
    exact ha
  rw [overflow_spill q hu x i (Nat.lt_of_not_ge he),
    overflow_spill q hu y i (by omega),h.letters i hi]

theorem Stay.fixed (h : Stay a x y) (hu : PulseRoute.Unique q) (ht : Total q)
    (ha : (packed a x).1.card ≤ B) :
    Window.fixed B q x = Window.fixed B q y := by
  have he : PulseRoute.tape q x = PulseRoute.tape q y := by unfold PulseRoute.tape; rw [h.masks]
  unfold Window.fixed GroupFlat.control GroupFlat.remain
  rw [he,h.spills hu ht ha]

theorem Stay.inactive (h : Stay a x y) (hu : PulseRoute.Unique q) (s : Fin m)
    (c : Fin (2^p)) (hc : q s = some c) (hne : c ≠ a) (B : ℕ) :
    (bank B q x).2 s = (bank B q y).2 s := by
  apply Prod.ext
  · change PulseRoute.length q x s = PulseRoute.length q y s
    unfold PulseRoute.length PulseRoute.tape
    rw [h.masks]
  funext j
  apply Fin.ext
  change (((bank B q x).2 s).2 j).val = (((bank B q y).2 s).2 j).val
  rw [bank_some q hu x s c hc,bank_some q hu y s c hc]
  have he : (packed c x).1.card = (packed c y).1.card := congrArg Finset.card (h.sites c)
  split
  · rename_i hi
    rw [dif_pos (show (packed c y).1.card ≤ B ∧ j.val < (packed c y).1.card by omega)]
    exact congrArg Fin.val (h.other hne _ _ rfl)
  rename_i hi
  rw [dif_neg (show ¬ ((packed c y).1.card ≤ B ∧ j.val < (packed c y).1.card) by omega)]

open OriginalAlphabet.GroupFlat (header half bound room front words control remain get)

theorem fixed_mask {B : ℕ} (he : Window.fixed B q x = Window.fixed B q y) :
    mask x = mask y := by
  have h (j : ℕ) (hj : j < header K m p) : control q x j = control q y j := by
    have h₀ : j < Window.beginAt K m p w B :=
      hj.trans_le ((Nat.le_add_right _ (half K m w B)).trans (Nat.le_succ _))
    have h₁ := h₀.trans_le (Window.start_le K m p w B)
    have ht := congrFun he ⟨j,h₁⟩
    simpa only [Window.fixed,Window.keep,GroupFlat.get,front,if_pos h₀,if_pos hj] using ht
  funext i
  apply PulseSparse.key_inj
  rw [← PulseRoute.tape_left q x,← PulseRoute.tape_left q y]
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < p+1
  · have heq := h _ (GroupFlat.offset (Fin.castAdd m i) hj)
    rw [GroupFlat.control,GroupFlat.control,GroupFlat.value _ _ hj,GroupFlat.value _ _ hj] at heq
    exact heq
  have hv : 2^(p+1) ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow ((PulseRoute.tape q x (Fin.castAdd m i)).isLt.trans_le hv),
      Nat.testBit_lt_two_pow ((PulseRoute.tape q y (Fin.castAdd m i)).isLt.trans_le hv)]

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Chart
section

/-! Arbitrary output columns can be summed after reindexing by the
active group. This is a bijection on basis labels, prior to imposing
any width, occupancy or parity promise. -/
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops
open HaarTail (PairWords)
open Tableaux (Word)
open ExteriorHaar (W Register)
open PulseCompact (Packed)
open scoped Classical
attribute [local instance 9000] space_complete
variable {k l r g : ℕ} {q w : Bool} {a : Fin g}

abbrev Label (k l g r : ℕ) := Register g r × PairWords k l g r

namespace Fiber

abbrev Payload (z : Fiber k l r q w a) := Word (size z) (r+r) × Field r

def orient (k l g r : ℕ) (w : Bool) :
    (Word (if w then l else k) (2*(g*r)) × Word (if w then k else l) (2*(g*r))) ≃
      PairWords k l g r := by
  cases w
  · exact Equiv.refl _
  exact Equiv.prodComm _ _

def rearrange (k l r : ℕ) (q w : Bool) (a : Fin g) :
    (Σ z : Fiber k l r q w a, Payload z) ≃
      (Others q a r × Field r) ×
        (Packed (if w then l else k) (letters r a) × Word (if w then k else l) (2*(g*r))) where
  toFun z := ((z.1.1,z.2.2),(⟨z.1.2.2.1,z.1.2.2.2,z.2.1⟩,z.1.2.1))
  invFun y := ⟨(y.1.1,y.2.2,⟨y.2.1.1,y.2.1.2.1⟩),y.2.1.2.2,y.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def chart (k l r : ℕ) (q w : Bool) (a : Fin g) :
    (Σ z : Fiber k l r q w a, Payload z) ≃ Label k l g r :=
  (rearrange k l r q w a).trans ((fieldView q a r).prodCongr
    (((PulseCompact.order _ (letters r a)).prodCongr (Equiv.refl _)).trans (orient k l g r w)))

def restore (z : Fiber k l r q w a) (s : Payload z) : Label k l g r :=
  chart k l r q w a ⟨z,s⟩

theorem read_restore (z : Fiber k l r q w a) (s : Payload z) (x : W k l g r) :
    read z x s = (x (restore z s).1).val (restore z s).2 := by
  cases w
  · exact congrFun (HaarPair.read_first (x (setWord z.1.val q a s.2)).val z.2.1)
      (PulseCompact.insert (letters r a) z.2.2.1 z.2.2.2.val s.1)
  exact congrFun (HaarPair.read_second (x (setWord z.1.val q a s.2)).val z.2.1)
    (PulseCompact.insert (letters r a) z.2.2.1 z.2.2.2.val s.1)

theorem assemble (q w : Bool) (a : Fin g) (x : W k l g r)
    {E : Type} [AddCommMonoid E] [Module ℂ E] (f : Label k l g r → E) :
    ∑ i : Label k l g r, (x i.1).val i.2 • f i =
      ∑ z : Fiber k l r q w a, ∑ s : Payload z, read z x s • f (restore z s) := by
  rw [← Equiv.sum_comp (chart k l r q w a),Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun s _ => ?_
  rw [read_restore]
  rfl

theorem restore_inj {z z' : Fiber k l r q w a} {s : Payload z} {s' : Payload z'}
    (h : restore z s = restore z' s') : z = z' :=
  congrArg Sigma.fst ((chart k l r q w a).injective h)

end Fiber
end FourierSchur.ExteriorTint.Local

end
end
