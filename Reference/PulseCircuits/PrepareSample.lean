import Reference.PulseCircuits.PrepareRoutes
import Reference.AlphabetCircuits.ActiveKeysPaidLeft

-- Pulse Slot Prepare Sample
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One common seed for every sector and both letters. The orientation is the physical transpose convention of the design distribution. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}

open PulseCompact (beside)
open ShuffleLift (slot slot_ket slot_run)
open HaarFinalParam (bits cut_pos)
open PaddedPhysical (countPower)
open OriginalAlphabet.VacuumGrid (seedSize)
variable {L D : ℕ} {u : ℝ}

open HaarLoops (States)
variable {d : Bool}

theorem exact_draw (e : 2^p*2^w = 2^bits L countPower D) (hL : 240 ≤ L) (u : ℝ)
    (x : Space m) :
    let b := bits L countPower D
    let n := library.length L D u
    let dist := library.sampler e hL u
    run (beside m (double (Hot.seeds n (library.choices b)))) (clean m (effort b n) x) =
      ∑ z, (Real.sqrt (dist.p z):ℂ) •
        slot (flat m (effort b n)) (branchKey (Hot.key e hL u) z) x := by sorry

def reindex (h : b = m) (r : Hot.Word b n) : Hot.Word m n := h ▸ r

theorem reindex_matrix {s : ℕ} (h : b = m) (e : s = 2^b) (t : s = 2^m) (r : Hot.Word b n) :
    PairLibrary.matrixCast t (run (Hot.digitCircuit (reindex h r))) =
      PairLibrary.matrixCast e (run (Hot.digitCircuit r)) := by sorry

theorem draw_reindex [Fintype I] (h : b = s) (r : I → Hot.Word b n) (f : I → ℂ)
    (hi : run (Hot.seeds n (library.choices b)) (ket (zeros _)) =
      ∑ z, f z • ket (Hot.label (r z))) (x : Space m) :
    run (beside m (double (Hot.seeds n (library.choices s)))) (clean m (effort s n) x) =
      ∑ z, f z • slot (flat m (effort s n)) (branchKey Hot.label (reindex h (r z))) x := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Design
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact preparation on each frame, with the design basis retained in the seed and an explicitly empty spare seed. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}

open PulseCompact (beside)
open ShuffleLift (slot slot_ket slot_run)
open HaarFinalParam (bits cut_pos)
open PaddedPhysical (countPower)
open OriginalAlphabet.VacuumGrid (seedSize)
variable {L D : ℕ} {u : ℝ}

open HaarLoops (States)

def sampledKey (h : bits L countPower D = p+w) (e : 2^p*2^w = 2^bits L countPower D)
    (hL : 240 ≤ L) (u : ℝ) (z : Fin (library.sampler e hL u).n) :=
  branchKey Hot.label (reindex h (library.sampleDigits e hL u z))

theorem positive (h : bits L countPower D = p+w) (hL : 240 ≤ L) (hu : 0 ≤ u) :
    0 < seed (p+w) (library.length L D u) := by sorry

theorem sampled (he : bits L countPower D = p+w) (e : 2^p*2^w = 2^bits L countPower D)
    (hL : 240 ≤ L) (hu : 0 ≤ u) (d : Bool)
    (A₀ : Frame p w K k) (A₁ : Frame p w K l) (v : States k l (2^p) (2^w)) :
    let n := library.length L D u
    let dist := library.sampler e hL u
    run (design K (p+w) n (positive he hL hu) d)
        (clean _ (effort (p+w) n) (ordered K p w (padData A₀ A₁ v))) =
      ∑ z, slot (flat _ _) (sampledKey he e hL u z)
        (ordered K p w (padData A₀ A₁ (seededData d dist v z))) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Generator
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same two-bank program has the exact stated price and is generated from the binary size request, in either direction. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open TMPlaceCore (fast_unsigned cat)
open SmallUniform (binary_k)
variable {B A N P W : ℕ → ℕ} {D : ℕ → Bool}

open Hot (bankLayout)
open OriginalAlphabet.PulseAddress (fmod)
open SmallUniform (indexed)
variable {G : ℕ → ℕ} {hn : ∀ i, 0 < G i+G i} {hs : ∀ i, 0 < seed (B i) (N i)}

open PulseCompact (beside)
open RowMove (beside_uniform)
open PaddedPhysical (countPower)
open HaarFinalParam (bits)
variable {F T : ℕ → ℕ} {u : ℝ}

theorem design_uniform (hg : Fast G) (hb : Fast B) (hN : Fast N) (hd : Fast D)
    (hk : ∀ i, 0 < G i) (hs : ∀ i, 0 < seed (B i) (N i)) :
    Uniform parameters (fun i => dataSize (G i) (G i) (B i+1)+effort (B i) (N i))
      (fun i => design (G i) (B i) (N i) (hs i) (D i)) := by sorry

theorem generated (hg : Fast G) (hp : Fast P) (hw : Fast W) (hf : Fast F) (ht : Fast T)
    (hd : Fast D) (hk : ∀ i, 0 < G i)
    (he : ∀ i, bits (F i) countPower (T i) = P i+W i)
    (hl : ∀ i, 240 ≤ F i) (hu : 0 ≤ u) :
    let n := fun i => library.length (F i) (T i) u
    let M := fun i => dataSize (G i) (G i) (P i+W i+1)+effort (P i+W i) (n i)
    let C := fun i => design (G i) (P i+W i) (n i) (positive (he i) (hl i) hu) (D i)
    Uniform parameters M C ∧ Uniform parameters M (fun i => dagger (C i)) ∧
      ∀ i, (C i).length = VacuumGrid.seedSize (F i) (T i) u +
        (G i+G i)*(23*VacuumGrid.seedSize (F i) (T i) u) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Gap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Insert the ordered blank flag bank inside a shared control, and preserve extra seed-register spectators. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}

open ShuffleLift (slot slot_block slot_run)
open Finset

theorem insert (e : Layout m b s) (t : Bits s) (x : Space b) (v : Bits a) :
    slot (flat m a) v (slot e t x) =
      slot (QueryPhysical.wires e a) t (slot (flat b a) v x) := by sorry

theorem after (x : Space b) (v : Bits a) (w : Bits m) :
    slot (flat b (a+m)) (join v w) x =
      slot (promote (flat b (a+m)) (flat a m)) w (slot (flat b a) v x) := by sorry

def keep (b s a m : ℕ) (C : Circuit (b+a)) :=
  place (promote (flat (b+s) (a+m)) (flat a m)) (place (QueryPhysical.wires (flat b s) a) C)

theorem keep_count (s m : ℕ) (C : Circuit (b+a)) :
    (keep b s a m C).length = C.length := by sorry

theorem keep_run [Fintype I] (C : Circuit (b+a)) (t : Bits s) (w : Bits m) (v : Bits a)
    (x : Space b) (key : I → Bits a) (f : I → Space b)
    (hc : run C (slot (flat b a) v x) = ∑ i, slot (flat b a) (key i) (f i)) :
    run (keep b s a m C) (slot (flat (b+s) (a+m)) (join v w) (slot (flat b s) t x)) =
      ∑ i, slot (flat (b+s) (a+m)) (join (key i) w) (slot (flat b s) t (f i)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Keep TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The mask bank and clock spectator widths are computed from the same binary request. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open TMPlaceCore (fast_unsigned cat)
open SmallUniform (binary_k)
variable {B A N P W : ℕ → ℕ} {D : ℕ → Bool}

variable {S M : ℕ → ℕ}

theorem border (b a m : ℕ) (i : Fin (b+a)) :
    i.val = (promote (flat b (a+m)) (flat a m) (.inl i)).val := by sorry

theorem keep_uniform (hb : Fast B) (hs : Fast S) (ha : Fast A) (hm : Fast M)
    {C : ∀ i, Circuit (B i+A i)} (hu : Uniform parameters (fun i => B i+A i) C) :
    Uniform parameters (fun i => B i+S i+(A i+M i))
      (fun i => keep (B i) (S i) (A i) (M i) (C i)) := by sorry

def loader (K b n m : ℕ) (hs : 0 < seed b n) (d : Bool) :=
  keep (dataSize K K (b+1)) ((K+K)*1) (effort b n) m (design K b n hs d)

theorem loader_uniform (hg : Fast N) (hb : Fast B) (hr : Fast A) (hm : Fast M)
    (hd : Fast D) (hn : ∀ i, 0 < N i) (ha : ∀ i, 0 < seed (B i) (A i)) :
    Uniform parameters (fun i => dataSize (N i) (N i) (B i+1)+(N i+N i)*1+
      (effort (B i) (A i)+M i))
      (fun i => loader (N i) (B i) (A i) (M i) (ha i) (D i)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Load
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The real occupied register after the design stage. Its clock and all the spare mask flags are unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}

open PulseCompact (beside)
open ShuffleLift (slot slot_ket slot_run)
open HaarFinalParam (bits cut_pos)
open PaddedPhysical (countPower)
open OriginalAlphabet.VacuumGrid (seedSize)
variable {L D : ℕ} {u : ℝ}

open HaarLoops (States)
variable (he : bits L countPower D = p+w) (e : 2^p*2^w = 2^bits L countPower D)
    (hL : 240 ≤ L) (hu : 0 ≤ u) (d : Bool)
    (A₀ : Frame p w K k) (A₁ : Frame p w K l) (v : States k l (2^p) (2^w))

def before (t : Bits m) :=
  slot (flat (Masked.total K p w) m) t (Masked.loaded K p w (padData A₀ A₁ v))

def branched (u : ℝ) (w₀ : Bits m) :=
  let dist := library.sampler e hL u
  ∑ z, before A₀ A₁ (seededData d dist v z) (join (sampledKey he e hL u z) w₀)

theorem enter (w₀ : Bits m) :
    let n := library.length L D u
    let C := loader K (p+w) n m (positive he hL hu) d
    run C (before A₀ A₁ v (join (zeros (effort (p+w) n)) w₀)) =
      branched he e hL d A₀ A₁ v u w₀ := by sorry

theorem leave (w₀ : Bits m) :
    let n := library.length L D u
    let C := loader K (p+w) n m (positive he hL hu) d
    run (dagger C) (branched he e hL d A₀ A₁ v u w₀) =
      before A₀ A₁ v (join (zeros (effort (p+w) n)) w₀) := by sorry

theorem key_injective (u : ℝ) : Function.Injective (sampledKey he e hL u) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Vacua Print Design
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Total binary seed requests. Every request maps to a positive level.
Consequently even requests below the accuracy threshold have available
walk digits and the very same loader can be generated on all inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open Model Model.Generation EffectiveLibraryBits
open NandCompiler (zeros ket)
open SmallEraseTM (parameters)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open OriginalAlphabet.ClockLift.Stripe (merge)
open OriginalAlphabet.GridPrinter (fadd fmul)
open PulseRoutePlace (transport relabel run_relabel transport_ket relabel_length)
open TMAdjoint (uniform_append uniform_dagger)
variable {n s k a : ℕ} {S K A W : ℕ → ℕ}

open OriginalAlphabet (designCoefficient coefficient_lower PairLibrary)
open OriginalAlphabet.ClockLift.Rack (groupBits localBits group_fast local_fast)
open OriginalAlphabet.Fan.Request (limit level dim exponent input_fast limit_fast level_fast
  prefixSize prefix_fast)
open OriginalAlphabet.ActiveKeys (start spectator spectator_fast)
open OriginalAlphabet.RationalPair (library)
open HaarFinalParam (bits cut power)
open PaddedPhysical (countPower)
open Prepare (loader seed effort)

theorem split_bits (K b : ℕ) :
    b = b - Moments.groupBits K b + Moments.groupBits K b := by sorry

theorem bit_sum (z : ℕ) :
    bits (OriginalAlphabet.Fan.Request.level z) countPower (dim z) = groupBits z + localBits z := by sorry

theorem cut_two {L : ℕ} (hL : 1 ≤ L) (c : ℕ) : 2 ≤ cut L c := by sorry

theorem walk_bits {L : ℕ} (hL : 1 ≤ L) (c d : ℕ) : 3 ≤ bits L c d := by sorry

theorem seed_total {L : ℕ} {a : ℝ} (hL : 1 ≤ L) (ha : 0 ≤ a) (d : ℕ) :
    0 < seed (bits L countPower d) (library.length L d a) := by sorry

abbrev walk (a : ℝ) (z : ℕ) := library.length (OriginalAlphabet.Fan.Request.level z) (dim z) a
abbrev memory (a : ℝ) (z : ℕ) := effort (groupBits z + localBits z) (walk a z)

theorem seed_positive {a : ℝ} (ha : 0 ≤ a) (z : ℕ) :
    0 < seed (groupBits z + localBits z) (walk a z) := by sorry

theorem walk_fast (a : ℝ) : Fast (walk a) := by sorry

theorem memory_fast (a : ℝ) : Fast (memory a) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Print Design Loader
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The spectator used by the occupied router is exactly the seed and
clock workspace of the shared walker. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open Model Model.Generation EffectiveLibraryBits
open NandCompiler (zeros ket)
open SmallEraseTM (parameters)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open OriginalAlphabet.ClockLift.Stripe (merge)
open OriginalAlphabet.GridPrinter (fadd fmul)
open PulseRoutePlace (transport relabel run_relabel transport_ket relabel_length)
open TMAdjoint (uniform_append uniform_dagger)
variable {n s k a : ℕ} {S K A W : ℕ → ℕ}

open OriginalAlphabet (designCoefficient coefficient_lower PairLibrary)
open OriginalAlphabet.ClockLift.Rack (groupBits localBits group_fast local_fast)
open OriginalAlphabet.Fan.Request (limit level dim exponent input_fast limit_fast level_fast
  prefixSize prefix_fast)
open OriginalAlphabet.ActiveKeys (start spectator spectator_fast)
open OriginalAlphabet.RationalPair (library)
open HaarFinalParam (bits cut power)
open PaddedPhysical (countPower)
open Prepare (loader seed effort)

abbrev initial (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  OriginalAlphabet.ActiveKeys.start (OriginalAlphabet.Fan.Request.limit z) (groupBits z) (localBits z) (OriginalAlphabet.ActiveKeys.spectator A C a dual (memory a) z)

def sampler (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) (z : ℕ) :
    Circuit (initial A C a dual z) :=
  loader (OriginalAlphabet.Fan.Request.limit z) (groupBits z + localBits z) (walk a z)
    (prefixSize A C a dual z) (seed_positive ha z) dual

theorem initial_fast (A C a : ℝ) (dual : Bool) : Fast (initial A C a dual) := by sorry

theorem sampler_uniform (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) :
    Uniform parameters (initial A C a dual) (sampler A C a dual ha) ∧
    Uniform parameters (initial A C a dual) (fun z => dagger (sampler A C a dual ha z)) := by sorry

theorem sampler_length (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) (z : ℕ) :
    let u := OriginalAlphabet.VacuumGrid.seedSize (OriginalAlphabet.Fan.Request.level z) (dim z) a
    (sampler A C a dual ha z).length = u + (OriginalAlphabet.Fan.Request.limit z+OriginalAlphabet.Fan.Request.limit z)*(23*u) := by sorry

theorem memory_size (a : ℝ) (z : ℕ) :
    memory a z = 2*OriginalAlphabet.VacuumGrid.seedSize (OriginalAlphabet.Fan.Request.level z) (dim z) a := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end
