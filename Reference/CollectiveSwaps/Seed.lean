import Reference.CollectiveSwaps.Outer
import Reference.PulseCircuits.PrepareSample
import Reference.PulseCircuits.VacuaSockets
import Reference.PulseCircuits.PortIntro
import Reference.AlphabetCircuits.GridRequestTM
import Reference.ExteriorPowers.ExteriorDualWoven
import Reference.PulseGeneration.RouteSwitchMass
import Reference.AlphabetCircuits.Generators
import Reference.CollectiveSwaps.RatioLarge
import Reference.ExteriorPowers.ExteriorTintClock
import Reference.PulseGeneration.Trace
import Reference.PulseGeneration.PathAccept

-- Main Swap Seed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem blank_join (s n : ℕ) : join (zeros s) (zeros n) = zeros (s+n) := by sorry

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
      2*(Prepare.seed (p+w) n + (K+K)*(23*Prepare.seed (p+w) n)) + U.length := by sorry

variable (he : bits L countPower D = p+w)
    (e : 2^p * 2^w = 2^bits L countPower D) (hL : 240 ≤ L) (ha : 0 ≤ a)
    (dual : Bool) (c : Frame p w K k) (f : Frame p w K l)

theorem initialize_packet (v : States k l (2^p) (2^w)) (m : ℕ) :
    let G := Prepare.loader K (p+w) (OriginalAlphabet.RationalPair.library.length L D a) m (Prepare.positive he hL ha) dual
    let y := Masked.loaded K p w (registerPair c f v)
    run G (ReachPad (Nat.le_add_right _ (keySize L D p w a + m)) y) =
      Prepare.branched he e hL dual c f v a (zeros m) := by sorry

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
      (P v) (P (target k l (2^p) (2^w) dual y v))‖ ≤ ‖v‖*δ := by sorry

theorem enter_all {U : Circuit (frameSize L D K p w a m)}
    (hs : ∀ (i : Sectors p w K), Steps he e hL dual (Stamp.entry i) (Stamp.exitWord i) y δ U) :
    Uses (install (OriginalAlphabet.RationalPair.library.length L D a) (Prepare.positive he hL ha) dual U)
      (Nat.le_add_right _ (keySize L D p w a + m)) dual y δ := by sorry

include he hL ha in
theorem frame_spare (K m : ℕ) :
    Masked.total K p w + 1 ≤ frameSize L D K p w a m := by sorry

end FourierSchur.MainSwap.Packet

end
end

-- Recursive Compiler Market Seed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      Prepare.branched he e hL dual c f v a (zeros m) := by sorry

end FourierSchur.MainSwap

end
end

-- Main Swap Slot
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Slot v lib p K j D G δ := by sorry

theorem ticket_iff : Ticket lib v p K j D G δ ↔ Slot v lib p K j D G δ := by sorry

theorem Ticket.compiles (h : Ticket lib v p K j D G δ)
    (hc : closesUnderWires lib) :
    Compiles lib (digitalStep p K j D) (K*G) (max 1 ((K:ℝ)/D)*G) δ := by sorry

theorem slot_compiles (h : Slot v lib p K j D G δ) (hc : closesUnderWires lib) :
    Compiles lib (digitalStep p K j D) (K*G) (max 1 ((K:ℝ)/D)*G) δ := by sorry

end FourierSchur.MainSwap

end
end

-- Exterior Tint Field
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    slice q a x T v (y,b) = T (v (setWord x q a b)) y := by sorry

theorem field_entry (v : Block m r) (y : Word m (r+r)) (b : Field r) (i j : Fin (r+r)) :
    fullEntries m (r*r) (r+r) true i j v (y,b) =
      ∑ s, if b s = i then v (y,Function.update b s j) else 0 := by sorry

theorem data_entry (v : Block m r) (y : Word m (r+r)) (b : Field r) (i j : Fin (r+r)) :
    fullEntries m (r*r) (r+r) false i j v (y,b) =
      (unitMatrix m i j *ᵥ fun y => v (y,b)) y := by sorry

theorem slice_field (q : Bool) (a : Fin g) (x : Register g r) (T : Data k l g r m)
    (i j : Row r) (v : W k l g r) :
    slice q a x T (localField k l r q a i j v) =
      fullEntries m (r*r) (r+r) true (finSumFinEquiv i) (finSumFinEquiv j) (slice q a x T v) := by sorry

theorem slice_data {a : Fin g} {w : Bool} {T : Data k l g r m} (h : Clause a w T)
    (q : Bool) (x : Register g r) (i j : Row r) (v : W k l g r) :
    slice q a x T (localData (standardData k l g r false w) a i j v) =
      fullEntries m (r*r) (r+r) false (finSumFinEquiv i) (finSumFinEquiv j) (slice q a x T v) := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    convertLetter r (finSumFinEquiv (Sum.inl i)) = finProdFinEquiv (0,i) := by sorry

theorem convert_right (i : Fin r) :
    convertLetter r (finSumFinEquiv (Sum.inr i)) = finProdFinEquiv (1,i) := by sorry

theorem same_alphabet (a : Fin g) (u : Fin (r+r)) :
    PulseCompact.letters r a (convertLetter r u) = letters r a u := by sorry

theorem same_outside (a : Fin g) (s : Finset (Fin k)) (x : Outside s (2*(g*r))) :
    OutsideOnly (letters r a) s x ↔ OutsideOnly (PulseCompact.letters r a) s x := by sorry

theorem same_insert (a : Fin g) (s : Finset (Fin k)) (x : Outside s (2*(g*r)))
    (u : Word s.card (r+r)) :
    PulseCompact.insert (letters r a) s x u =
    PulseCompact.insert (PulseCompact.letters r a) s x (convertLetter r ∘ u) := by sorry

theorem sliceL_at (q : Bool) (a : Fin g) (z : Register g r)
    (s : Finset (Fin k)) (x : Outside s (2*(g*r))) (y : Word l (2*(g*r)))
    (v : W k l g r) (u : Word s.card (r+r)) (b : Field r) :
    slice q a z (takeL a s x y) v (u,b) =
      (v (setWord z q a b)).val
        (PulseCompact.insert (PulseCompact.letters r a) s x (convertLetter r ∘ u),y) := by sorry

theorem sliceR_at (q : Bool) (a : Fin g) (z : Register g r)
    (s : Finset (Fin l)) (x : Outside s (2*(g*r))) (y : Word k (2*(g*r)))
    (v : W k l g r) (u : Word s.card (r+r)) (b : Field r) :
    slice q a z (takeR a s x y) v (u,b) =
      (v (setWord z q a b)).val
        (y,PulseCompact.insert (PulseCompact.letters r a) s x (convertLetter r ∘ u)) := by sorry

open PulseSlot.Variable (Frame live_tracks)
open PulseSlot.Variable.Physical.Masked.Link (source group tagged)
open PulseRoute (packed Source)
variable {K p w : ℕ}

theorem masked_size (a : Fin (2^p)) (c : Frame p w K k) (u : Source p w k) :
    (packed (group true a) (source (c.fill u))).1.card = (packed a u).1.card := by sorry

theorem masked_letter (a : Fin (2^p)) (c : Frame p w K k) (u : Source p w k)
    (i : Fin (packed (group true a) (source (c.fill u))).1.card)
    (j : Fin (packed a u).1.card) (he : i.val = j.val) :
    (packed (group true a) (source (c.fill u))).2.2 i = (packed a u).2.2 j := by sorry

theorem packed_masked (a : Fin (2^p)) (c : Frame p w K k) (s : Finset (Fin k))
    (x : Outside s (2*(2^p*2^w))) (hx : OutsideOnly (letters (2^w) a) s x)
    (u : Word s.card (2^w+2^w)) :
    let z := PulseCompact.insert (letters (2^w) a) s x u
    let t := packed (group true a) (source (c.fill z))
    t.1.card = s.card ∧ ∀ (i : Fin t.1.card) (j : Fin s.card), i.val = j.val →
      t.2.2 i = convertLetter (2^w) (u j) := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Hamilton
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    fullHamiltonian m (r*r) (r+r) false (slice q a x T v) := by sorry

theorem slice_contract (h : Clause a w T) (q : Bool) (x : Register g r) (v : W k l g r) :
    slice q a x T (contractSum (localData (standardData k l g r false w) a)
      (localField k l r q a) v) =
    fullHamiltonian m (r*r) (r+r) true (slice q a x T v) := by sorry

theorem slice_generator (h : Clause a w T) (q : Bool) (x : Register g r)
    (d : Bool) (v : W k l g r) (t : ℝ) :
    ((((-(ExteriorDual.signedTime (w && d) t) / (r:ℝ) : ℝ) : ℂ) * Complex.I) •
      fullHamiltonian m (r*r) (r+r) (w && d)) (slice q a x T v) =
      slice q a x T (((((-t:ℝ) : ℂ) * Complex.I) • standardHamilton k l r d w q a) v) := by sorry

theorem slice_phase (h : Clause a w T) (q : Bool) (x : Register g r)
    (d : Bool) (v : W k l g r) (t : ℝ) :
    slice q a x T (ExteriorFlow.phase (standardHamilton k l r d w q a) (-t) v) =
    QueryPrecision.evolution (fullHamiltonian m (r*r) (r+r) (w && d)) r
      (ExteriorDual.signedTime (w && d) t) (slice q a x T v) := by sorry

theorem slice_woven (h : Clause a w T) (q : Bool) (x : Register g r)
    (d : Bool) (v : W k l g r) (t : ℝ) (f : ExteriorDual.Vector m r)
    (hf : slice q a x T v = ExteriorDual.woven m r f) :
    slice q a x T (ExteriorFlow.phase (standardHamilton k l r d w q a) (-t) v) =
    ExteriorDual.woven m r (ExteriorDual.pulse m r (w && d) t f) := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Mass
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    groupWord (setWord x q a b) q a = b := by sorry

theorem replace_twice (q : Bool) (a : Fin g) (x : Register g r) (b c : Field r) :
    setWord (setWord x q a b) q a c = setWord x q a c := by sorry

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
    ‖slice q a z T v‖^2 = ∑ b, ∑ w, ‖T (v (setWord z q a b)) w‖^2 := by sorry

theorem split_fields (q : Bool) (a : Fin g) (v : W k l g r) :
    ‖v‖^2 = ∑ z : Others q a r, ∑ b, ‖v (setWord z.val q a b)‖^2 := by sorry

theorem takeL_mass (a : Fin g) (v : States k l g r) :
    ‖v‖^2 = ∑ y : Word l (2*(g*r)), ∑ s : Finset (Fin k),
      ∑ x : Spectators (letters r a) s, ∑ w, ‖takeL a s x.val y v w‖^2 := by sorry

theorem sliceL_mass (q : Bool) (a : Fin g) (v : W k l g r) :
    ‖v‖^2 = ∑ z : Others q a r, ∑ y : Word l (2*(g*r)), ∑ s : Finset (Fin k),
      ∑ x : Spectators (letters r a) s, ‖slice q a z.val (takeL a s x.val y) v‖^2 := by sorry

theorem takeR_mass (a : Fin g) (v : States k l g r) :
    ‖v‖^2 = ∑ y : Word k (2*(g*r)), ∑ s : Finset (Fin l),
      ∑ x : Spectators (letters r a) s, ∑ w, ‖takeR a s x.val y v w‖^2 := by sorry

theorem sliceR_mass (q : Bool) (a : Fin g) (v : W k l g r) :
    ‖v‖^2 = ∑ z : Others q a r, ∑ y : Word k (2*(g*r)), ∑ s : Finset (Fin l),
      ∑ x : Spectators (letters r a) s, ‖slice q a z.val (takeR a s x.val y) v‖^2 := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Carry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    carry k l σ v z = v (reindex σ z) := by sorry

theorem carry_iff (v : W k l g r) :
    Alternating v ↔ ∀ σ, carry k l σ v = parity σ • v := by sorry

theorem carry_data (σ : Order (Bool × Fin g) r) (v : W k l g r) (D : Op (States k l g r)) :
    onData (Register g r) (States k l g r) D (carry k l σ v) =
      carry k l σ (onData (Register g r) (States k l g r) D v) := by sorry

theorem carry_field (σ : Order (Bool × Fin g) r) (v : W k l g r) (q : Bool) (a : Fin g)
    (i j : Row r) :
    localField k l r q a i j (carry k l σ v) = carry k l σ (localField k l r q a i j v) := by sorry

theorem carry_hamilton (σ : Order (Bool × Fin g) r) (v : W k l g r) (q d w : Bool) (a : Fin g) :
    standardHamilton k l r d w q a (carry k l σ v) =
      carry k l σ (standardHamilton k l r d w q a v) := by sorry

theorem Alternating.standard {v : W k l g r} (h : Alternating v) (q d w : Bool)
    (a : Fin g) (t : ℝ) :
    Alternating (ExteriorFlow.phase (standardHamilton k l r d w q a) t v) := by sorry

theorem Alternating.basis {v : W k l g r} (h : Alternating v) (p : HaarPulse.Pulse g r) :
    Alternating (route k l p v) := by sorry

theorem Alternating.back {v : W k l g r} (h : Alternating v) (p : HaarPulse.Pulse g r) :
    Alternating (unroute k l p v) := by sorry

theorem Alternating.groups {v : W k l g r} (h : Alternating v) (d : Bool)
    (u : ExteriorFlow.Choice) (L : List (Fin g)) (t : ℝ) :
    Alternating (ExteriorHaar.rawGroups k l r d u L t v) := by sorry

theorem Alternating.pulse {v : W k l g r} (h : Alternating v) (hg : ∃ b : ℕ, g = 2^b)
    (d : Bool) (u : ExteriorFlow.Choice) (t : ℝ) :
    Alternating (ExteriorTint.Masked.pulse hg d u t v) := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Machine Wrap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    {T : Circuit m} (h : Trace T C u) : Trace T (wrap a K p w n d v C) u := by sorry

theorem wrap_bill (d : Bool) (v : Choice) {C : Circuit (span a K p w n)}
    {T : Circuit m} (h : Trace T C u) (hc : C.length ≤ b + u*T.length) :
    let R := wrap a K p w n d v C
    Trace T R u ∧ Trace (dagger T) (dagger R) u ∧
    ∃ i ≤ b+2*K*(p+41), R.length = i + u*T.length ∧ (dagger R).length = i + u*T.length := by sorry

end FourierSchur.ExteriorTint.Masked

end
end

-- Exterior Tint Stay
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (PulseCompact.insert (letters (2^w) a) s x v) := by sorry

variable {a : Fin (2^p)} {x y : Source p w k}

theorem Stay.frame (h : Stay a x y) (c : Frame p w K k) :
    Stay (group true a) (source (c.fill x)) (source (c.fill y)) := by sorry

theorem stay_masked (a : Fin (2^p)) (c : Frame p w K k) (s : Finset (Fin k))
    (x : Outside s (2*(2^p*2^w))) (u v : Word s.card (2^w+2^w)) :
    Stay (group true a) (source (c.fill (PulseCompact.insert (letters (2^w) a) s x u)))
      (source (c.fill (PulseCompact.insert (letters (2^w) a) s x v))) := by sorry

theorem Stay.sites (h : Stay a x y) (c : Fin (2^p)) :
    (packed c x).1 = (packed c y).1 := by sorry

theorem Stay.other (h : Stay a x y) {c : Fin (2^p)} (hc : c ≠ a)
    (i : Fin (packed c x).1.card) (j : Fin (packed c y).1.card) (he : i.val = j.val) :
    (packed c x).2.2 i = (packed c y).2.2 j := by sorry

theorem stay_group (z : Register g r) {q d : Bool} {a c : Fin g}
    (h : (d,c) ≠ (q,a)) (b : Field r) :
    groupWord (setWord z q a b) d c = groupWord z d c := by sorry

theorem active_group (z : Register g r) (q : Bool) (a : Fin g) (b : Field r) :
    groupWord (setWord z q a b) q a = b := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Fiber
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    size z ≤ K := by sorry

def select (z : Fiber k l r q w a) : Data k l g r (size z) := by
  cases w
  · exact takeL a z.2.2.1 z.2.2.2.val z.2.1
  exact takeR a z.2.2.1 z.2.2.2.val z.2.1

theorem clause (z : Fiber k l r q w a) : Clause a w (select z) := by sorry

def read (z : Fiber k l r q w a) : W k l g r →L[ℂ] Block (size z) r :=
  slice q a z.1.val (select z)

theorem mass (q w : Bool) (a : Fin g) (x : W k l g r) :
    ∑ z : Fiber k l r q w a, ‖read z x‖^2 = ‖x‖^2 := by sorry

theorem defect {δ : ℝ} (x : W k l g r)
    {E : Type} [NormedAddCommGroup E] {D : Fiber k l r q w a → E}
    (h : ∀ z, ‖D z‖ ≤ δ * ‖read z x‖) :
    (∑ z, ‖D z‖^2) ≤ (δ*‖x‖)^2 := by sorry

end Fiber
end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Routed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖route k l p x‖ = ‖x‖ := by sorry

theorem routed_norm (hg : ∃ j : ℕ, g = 2^j) (d : Bool) (v : Choice) (G : List (Fin g))
    (t : ℝ) (x : W k l g r) :
    ‖rawGroups k l r d v G t (route k l (routing r hg d v) x)‖ = ‖x‖ := by sorry

theorem Alternating.sequence {x : W k l g r} (h : Alternating x)
    (hg : ∃ j : ℕ, g = 2^j) (d : Bool) (v : ℕ → Choice) (t : ℕ → ℝ) (n : ℕ) :
    Alternating (ExteriorFlow.run
      (fun i => (ExteriorFlow.install k l r hg d (v i)).hamilton) t x n) := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Spill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    spill B q x = spill B q y := by sorry

theorem Stay.fixed (h : Stay a x y) (hu : PulseRoute.Unique q) (ht : Total q)
    (ha : (packed a x).1.card ≤ B) :
    Window.fixed B q x = Window.fixed B q y := by sorry

theorem Stay.inactive (h : Stay a x y) (hu : PulseRoute.Unique q) (s : Fin m)
    (c : Fin (2^p)) (hc : q s = some c) (hne : c ≠ a) (B : ℕ) :
    (bank B q x).2 s = (bank B q y).2 s := by sorry

open OriginalAlphabet.GroupFlat (header half bound room front words control remain get)

theorem fixed_mask {B : ℕ} (he : Window.fixed B q x = Window.fixed B q y) :
    mask x = mask y := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Chart
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    read z x s = (x (restore z s).1).val (restore z s).2 := by sorry

theorem assemble (q w : Bool) (a : Fin g) (x : W k l g r)
    {E : Type} [AddCommMonoid E] [Module ℂ E] (f : Label k l g r → E) :
    ∑ i : Label k l g r, (x i.1).val i.2 • f i =
      ∑ z : Fiber k l r q w a, ∑ s : Payload z, read z x s • f (restore z s) := by sorry

theorem restore_inj {z z' : Fiber k l r q w a} {s : Payload z} {s' : Payload z'}
    (h : restore z s = restore z' s') : z = z' := by sorry

end Fiber
end FourierSchur.ExteriorTint.Local

end
end
