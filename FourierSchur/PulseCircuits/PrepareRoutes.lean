import FourierSchur.PulseCircuits.PhysicalGuard
import FourierSchur.PulseGeneration.MatrixOutside

-- Pulse Slot Prepare Routes
section

/-! Binary addresses for conditional seed exchange and for carrying the two seed copies past arbitrary spectators. -/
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

open EffectiveLibraryBinary (nat_eq nat_lt nat_sub)

def sw (b a j : ℕ) := if j = a+a then b else b+1+j

theorem sw_val (j : Fin (a+a+1)) : sw b a j.val = (routing b a (.inl j)).val := by
  obtain ⟨x,rfl⟩ := (flat (a+a) 1).surjective j
  cases x with
  | inl x =>
    change (if x.val = a+a then _ else _) = _
    rw [if_neg x.isLt.ne]
    simp [routing,promote,flat,turn]
  | inr x =>
    rw [Subsingleton.elim x 0]
    simp [routing,promote,flat,turn,sw]
    erw [bitLayout_index]
    rfl

theorem sw_fast (hb : Fast B) (ha : Fast A) :
    Fast (fun z : ℕ × ℕ => sw (B z.1) (A z.1) z.2) := by
  have hi := fast_id (α:=ℕ × ℕ)
  exact A2TM.choose (nat_eq.comp (hi.snd.pair ((fadd ha ha).comp hi.fst)))
    (hb.comp hi.fst) (fadd ((fadd hb (fast_const 1)).comp hi.fst) hi.snd)

theorem swapper_uniform (hb : Fast B) (ha : Fast A) (hp : ∀ i, 0 < A i) :
    Uniform parameters (fun i => B i+1+(A i+A i)) (fun i => swapper (B i) (hp i)) :=
  Rewire.uniform (DigitalPulse.Edge.Echo.uniform_exchange ha hp)
    (fun i => routing (B i) (A i)) id (binary_k _)
    _ (fadd (fadd hb (fast_const 1)) (fadd ha ha)) (fun _ => rfl)
    (fun i => sw (B i) (A i)) (sw_fast hb ha) (fun _ _ => sw_val _)

theorem active_val (j : Fin (b+a)) : j.val = (active b a (.inl j)).val := by
  obtain ⟨x,rfl⟩ := (flat b a).surjective j
  cases x <;> simp [active,promote,flat]

def extendAddr (n b : ℕ) (addr : ℕ → ℕ) (j : ℕ) :=
  if j < b then addr j else n+(j-b)

theorem extended_val (e : Layout n b m) (addr : ℕ → ℕ)
    (h : ∀ j : Fin b, addr j.val = (e (.inl j)).val) (j : Fin (b+a)) :
    extendAddr n b addr j.val = (QueryPhysical.wires e a (.inl j)).val := by
  obtain ⟨x,rfl⟩ := (flat b a).surjective j
  cases x with
  | inl x =>
    rw [Hot.wires_left]
    change (if x.val < b then addr x.val else _) = _
    rw [if_pos x.isLt,h]
    rfl
  | inr x =>
    rw [Hot.wires_right]
    change (if b+x.val < b then _ else n+(b+x.val-b)) = n+x.val
    rw [if_neg (by omega)]
    omega

theorem extended_fast (hn : Fast N) (hb : Fast B) {addr : ℕ → ℕ → ℕ}
    (h : Fast (fun z : ℕ × ℕ => addr z.1 z.2)) :
    Fast (fun z : ℕ × ℕ => extendAddr (N z.1) (B z.1) (addr z.1) z.2) := by
  have hi := fast_id (α:=ℕ × ℕ)
  have hv := hi.snd.pair (hb.comp hi.fst)
  exact A2TM.choose (nat_lt.comp hv) h (fadd (hn.comp hi.fst) (nat_sub.comp hv))

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Switch TM
section

/-! A single machine prints the doubly controlled letter and both seed exchanges from binary parameters. -/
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

theorem wired {R : ℕ → ℕ} {C : ∀ i, Circuit (B i+A i)}
    (hb : Fast B) (ha : Fast A) (hn : Fast N) (e : ∀ i, Layout (N i) (B i) (R i))
    (addr : ℕ → ℕ → ℕ) (h : Fast (fun z : ℕ × ℕ => addr z.1 z.2))
    (he : ∀ i j, addr i j.val = (e i (.inl j)).val)
    (hu : Uniform parameters (fun i => B i+A i) C) :
    Uniform parameters (fun i => N i+A i) (fun i => place (QueryPhysical.wires (e i) (A i)) (C i)) :=
  Rewire.uniform hu (fun i => QueryPhysical.wires (e i) (A i)) id (binary_k _)
    _ (fadd hn ha) (fun _ => rfl)
    (fun i => extendAddr (N i) (B i) (addr i)) (extended_fast hn hb h) (fun i j => extended_val (e i) (addr i) (he i) j)

theorem central_uniform {C : ∀ i, Circuit (B i+A i)} (hb : Fast B) (ha : Fast A)
    (hu : Uniform parameters (fun i => B i+A i) C) :
    Uniform parameters (fun i => B i+1+(A i+A i)) (fun i => central (B i) (A i) (C i)) := by
  have hd := fadd ha ha
  have ht := (fast_id (α:=ℕ × ℕ)).snd
  have hh := Rewire.uniform (M:=fun i => B i+(A i+A i)) hu (fun i => active (B i) (A i))
    id (binary_k _) _ (fadd hb hd) (fun _ => rfl) (fun _ i => i) ht (fun _ j => active_val j)
  exact wired hb hd (fadd hb (fast_const 1)) (fun i => flat (B i) 1)
    (fun _ i => i) ht (fun _ _ => rfl) hh

theorem toggle_uniform {C : ∀ i, Circuit (B i+A i)} (hb : Fast B) (ha : Fast A)
    (hp : ∀ i, 0 < A i) (hu : Uniform parameters (fun i => B i+A i) C) :
    Uniform parameters (fun i => B i+1+(A i+A i)) (fun i => toggle (B i) (hp i) (C i)) :=
  let h := swapper_uniform hb ha hp
  TMAdjoint.uniform_append (TMAdjoint.uniform_append h (central_uniform hb ha hu))
    (TMAdjoint.uniform_dagger h)

theorem seed_fast (hb : Fast B) (hn : Fast N) : Fast (fun i => seed (B i) (N i)) :=
  fmul hn (EffectiveLibraryBinary.nat_mul.comp
    ((EffectiveLibraryBinary.nat_sub.comp (hb.pair (fast_const 1))).pair
      (fast_const (library.count+1))))

theorem seeds_uniform (hb : Fast B) (hn : Fast N) : Uniform parameters
    (fun i => seed (B i) (N i)) (fun i => Hot.seeds (N i) (library.choices (B i))) :=
  by
    have h := pull Hot.Prelude.bare_uniform (request_fast hb hn (fast_const false))
    dsimp only [Hot.Prelude.bare,Hot.Prelude.work,Hot.Prelude.n,Hot.Prelude.m,request] at h
    exact h

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Sites
section

/-! The two words use one shared design distribution. Only right-hand sites are conjugated in the dual case. -/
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

def row (b n : ℕ) (h : 0 < seed b n) (d : Bool) :=
  toggle (b+1) h (one b n d)

abbrev effort (b n : ℕ) := seed b n + seed b n

theorem row_count (h : 0 < seed b n) (d : Bool) :
    (row b n h d).length = 23*seed b n := by
  rw [row,toggle_length,one,codedLetter,place_length,oriented_length,Hot.walk_length]
  unfold seed
  ring

def sheet (K b n : ℕ) (h : 0 < seed b n) (d : Bool) :=
  sweep (dataWires K K (b+1)) (effort b n) (fun i => row b n h (onRight d i)) (Hot.siteOrder K K)

theorem sheet_count (K : ℕ) (h : 0 < seed b n) (d : Bool) :
    (sheet K b n h d).length = (K+K)*(23*seed b n) := by
  rw [sheet,sweep_length _ _ _ _ (fun _ => row_count h _),Hot.siteOrder,
    List.length_map,List.length_finRange]

def payload (z : Hot.Word b n) (d : Bool) := plainLetter (oriented d (Hot.digitCircuit z))

def controlled (E : Site K K → Circuit (b+2)) (d : Bool) (z : Hot.Word b n) :=
  ∀ i, PulseSparsePlace.Controls (payload z (onRight d i)) (E i)

theorem sheet_action (K : ℕ) (h : 0 < seed b n) (d : Bool) :
    ∃ E : Hot.Word b n → Site K K → Circuit (b+2),
      (∀ z, controlled (E z) d z) ∧
      Branches (branchKey Hot.label) (sheet K b n h d)
        (fun z => run (Hot.batch (dataWires K K (b+1)) (E z) (Hot.siteOrder K K))) := by
  choose E _ hE using fun (z : Hot.Word b n) (i : Site K K) =>
    PulseSparsePlace.control (payload z (onRight d i))
  refine ⟨E,hE,sweep_action _ (fun i => ?_) _⟩
  exact toggle_action h ((Hot.walk_action b n).orient (onRight d i))
    (disabled b n (onRight d i)) (fun z => hE z i)

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Lane
section

/-! Exact matrix entries for each occupied letter with the untouched high mask bit. -/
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

open BitCircuit (width code Encoding)
open BinaryQFT (number number_injective)
open VacuumGrid (number_rename number_letter)

theorem read_letter (e : 2^p*2^w = 2^(p+w)) (x : CharAt p w) :
    letterIndex e (code x ∘ low p w) = x := by
  apply Fin.ext
  rw [number_letter]
  exact (number_rename (Variable.letter_width p w).symm (code x)).trans (PulseGrid.number_fin _)

theorem same_mask (x y : Bool) :
    (code x : Bits 1) = code y ↔ x = y := Encoding.inj.eq_iff

theorem lane_entry {e : 2^p*2^w = 2^(p+w)} {d : Bool} {z : Hot.Word (p+w) n}
    {E : Circuit (p+w+2)} {C : Circuit (width (CharAt p w))}
    (he : PulseSparsePlace.Controls (payload z d) E)
    (hc : Variable.Letter (p:=p) (w:=w) C (digitChange e d z))
    (x y : Initial p w K) (i : Fin K) :
    run E (ket (lane x i)) (lane y i) =
      if y.1 i = x.1 i then
        if x.1 i then run C (ket (code (x.2 i))) (code (y.2 i))
        else ket (code (x.2 i)) (code (y.2 i))
      else 0 := by
  have hi : (code (y.2 i) ∘ low p w) = (code (x.2 i) ∘ low p w) ↔
      code (y.2 i) = code (x.2 i) :=
    ⟨fun h => (low p w).surjective.injective_comp_right h,fun h => by rw [h]⟩
  unfold lane digits
  rw [← split_pack,he,split_ket]
  simp only [show code (y.1 i) 0 = y.1 i from rfl]
  by_cases ht : y.1 i = x.1 i
  · erw [if_pos ht,ht,if_pos rfl]
    cases h : x.1 i
    · simp only [Bool.false_eq_true,if_false,ket,EuclideanSpace.single_apply]
      exact if_congr hi rfl rfl
    · simp only [if_true]
      erw [payload,letter_entry e,read_letter e (y.2 i),read_letter e (x.2 i),hc]
      rfl
  · erw [if_neg ht,if_neg (mt (same_mask _ _).mp ht)]
    split <;> simp

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Plan
section

/-! Enumerate both words in physical order using a bounded binary site counter. -/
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

def pos (h : 0 < K+K) (j : ℕ) : Site K K :=
  finSumFinEquiv.symm ⟨j%(K+K),Nat.mod_lt j h⟩

theorem pos_value (h : 0 < K+K) (j : ℕ) :
    (finSumFinEquiv (pos h j)).val = j%(K+K) := by rw [pos,Equiv.apply_symm_apply]

def piece (hn : ∀ i, 0 < G i+G i) (hs : ∀ i, 0 < seed (B i) (N i)) (D : ℕ → Bool)
    (i j : ℕ) :=
  let u := pos (hn i) j
  place (QueryPhysical.wires (bankLayout (dataWires (G i) (G i) (B i+1)) u)
    (effort (B i) (N i))) (row (B i) (N i) (hs i) (onRight (D i) u))

theorem listed (i : ℕ) :
    SmallUniform.rows (piece hn hs D) (fun i => G i+G i) i =
      sheet (G i) (B i) (N i) (hs i) (D i) := by
  have hr : (List.finRange (G i+G i)).map Fin.val = List.range (G i+G i) := by
    apply List.ext_getElem <;> simp
  rw [SmallUniform.rows,← hr,List.flatMap_map,sheet,sweep,Hot.siteOrder,List.flatMap_map]
  apply congrArg (fun f => (List.finRange (G i+G i)).flatMap f)
  funext j
  have hj : pos (hn i) j.val = finSumFinEquiv.symm j :=
    congrArg finSumFinEquiv.symm (Fin.ext (Nat.mod_eq_of_lt j.isLt))
  exact congrArg (fun u : Site (G i) (G i) =>
    place (QueryPhysical.wires (bankLayout (dataWires (G i) (G i) (B i+1)) u)
      (effort (B i) (N i))) (row (B i) (N i) (hs i) (onRight (D i) u))) hj

theorem hand_fast (hn : ∀ i, 0 < G i+G i) (hg : Fast G) (hd : Fast D) :
    Fast (fun z : ℕ => onRight (D z.unpair.1) (pos (hn z.unpair.1) z.unpair.2)) := by
  simp only [← Hot.side_eq,pos_value]
  have h := hg.comp TMPair.unpair.fst
  have hm := fmod TMPair.unpair.snd (fadd h h)
  have hh := A2TM.choose (EffectiveLibraryBinary.nat_lt.comp (hm.pair h))
    (fast_const false) (hd.comp TMPair.unpair.fst)
  simpa only [Hot.side,decide_eq_true_eq] using hh

theorem row_uniform (hb : Fast B) (hN : Fast N) (hs : ∀ i, 0 < seed (B i) (N i))
    (hd : Fast D) :
    Uniform parameters (fun i => B i+2+effort (B i) (N i))
      (fun i => row (B i) (N i) (hs i) (D i)) :=
  toggle_uniform (fadd hb (fast_const 1)) (seed_fast hb hN) hs (one_uniform hb hN hd)

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Word
section

/-! The product over the occupied set equals the variable-length word action, including every inactive coordinate. -/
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

open BitCircuit (width code Encoding)
open GridTensorCore (read)
open HaarLoops (States)
variable {e : 2^p*2^w = 2^(p+w)} {d : Bool} {z : Hot.Word (p+w) n}

theorem line_entry {E : Fin K → Circuit (p+w+2)} {C : Circuit (width (CharAt p w))}
    {D : Circuit (width (Initial p w K))}
    (he : ∀ i, PulseSparsePlace.Controls (payload z d) (E i))
    (hc : Variable.Letter (p:=p) (w:=w) C (digitChange e d z))
    (hd : gated K (2*(2^p*2^w)) C D)
    (x y : Initial p w K) :
    (∏ i, run (E i) (ket (lane x i)) (lane y i)) = run D (ket (code x)) (code y) := by
  erw [gate_entry hd x.1 y.1 x.2 y.2]
  have hentry := fun i => lane_entry (he i) hc x y i
  simp only [hentry]
  by_cases h : y.1 = x.1
  · simp [h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [if_neg h]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [if_neg hi]

theorem pair_entry {E : Site K K → Circuit (p+w+2)}
    {C D : Circuit (width (CharAt p w))} {A B : Circuit (width (Initial p w K))}
    (he : controlled E d z)
    (hc : Variable.Letter (p:=p) (w:=w) C (digitChange e false z))
    (hd : Variable.Letter (p:=p) (w:=w) D (digitChange e d z))
    (ha : gated K (2*(2^p*2^w)) C A) (hb : gated K (2*(2^p*2^w)) D B)
    (x y : Pair p w K) :
    run (Hot.batch (dataWires K K (p+w+1)) E (Hot.siteOrder K K)) (ket (words x)) (words y) =
      run (both A B) (ket (code x)) (code y) := by
  erw [sweep_tensor (dataWires K K (p+w+1)) E _ (Hot.sites_nodup K K) (fun _ => Hot.sites_full _),
    Fintype.prod_sum_type,both_entry]
  have hl := line_entry (E:=fun i => E (.inl i)) (fun i => he (.inl i)) hc ha x.1 y.1
  have hr := line_entry (E:=fun i => E (.inr i)) (fun i => he (.inr i)) hd hb x.2 y.2
  rw [← hl,← hr]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    exact congrArg₂ (fun a b => run (E (.inl i)) (ket a) b)
      (Masked.source_left x i) (Masked.source_left y i)
  · apply Finset.prod_congr rfl
    intro i _
    exact congrArg₂ (fun a b => run (E (.inr i)) (ket a) b)
      (Masked.source_right x i) (Masked.source_right y i)

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Whole TM
section

/-! Definition 2.1 for one shared label across both words, with both iteration counts read in binary. -/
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

theorem effort_fast (hb : Fast B) (hN : Fast N) :
    Fast (fun i => effort (B i) (N i)) :=
  fadd (seed_fast hb hN) (seed_fast hb hN)

theorem piece_uniform (hg : Fast G) (hb : Fast B) (hN : Fast N) (hd : Fast D)
    (hn : ∀ i, 0 < G i+G i) (hs : ∀ i, 0 < seed (B i) (N i)) :
    Uniform parameters (fun z => dataSize (G z.unpair.1) (G z.unpair.1) (B z.unpair.1+1)+
      effort (B z.unpair.1) (N z.unpair.1)) (indexed (piece hn hs D)) := by
  let addr := fun (z j : ℕ) => j + (B z.unpair.1+2) * (z.unpair.2 % (G z.unpair.1+G z.unpair.1))
  have ht := fadd hb (fast_const 2)
  have hg' := fadd hg hg
  have hf : Fast (fun t : ℕ × ℕ => addr t.1 t.2) := by
    have h := fast_id (α:=ℕ × ℕ)
    have u := TMPair.unpair.comp h.fst
    exact fadd h.snd (fmul (ht.comp u.fst) (fmod u.snd (hg'.comp u.fst)))
  have hu := row_uniform (hb.comp TMPair.unpair.fst) (hN.comp TMPair.unpair.fst)
    (fun z => hs z.unpair.1) (hand_fast hn hg hd)
  refine wired (ht.comp TMPair.unpair.fst) ((effort_fast hb hN).comp TMPair.unpair.fst)
    ((fmul hg' ht).comp TMPair.unpair.fst)
    (fun z => bankLayout (dataWires (G z.unpair.1) (G z.unpair.1) (B z.unpair.1+1))
      (pos (hn z.unpair.1) z.unpair.2)) addr hf ?_ hu
  intro z j
  erw [Hot.bankLayout_at]
  change _ = j.val + (B z.unpair.1+2) * (finSumFinEquiv (pos (hn z.unpair.1) z.unpair.2)).val
  rw [pos_value]

theorem sheet_uniform (hg : Fast G) (hb : Fast B) (hN : Fast N) (hd : Fast D)
    (hn : ∀ i, 0 < G i) (hs : ∀ i, 0 < seed (B i) (N i)) :
    Uniform parameters (fun i => dataSize (G i) (G i) (B i+1)+effort (B i) (N i))
      (fun i => sheet (G i) (B i) (N i) (hs i) (D i)) := by
  have hw := fadd (fmul (fadd hg hg) (fadd hb (fast_const 2))) (effort_fast hb hN)
  have h : ∀ i, 0 < G i+G i := fun i => Nat.add_pos_left (hn i) _
  have he : SmallUniform.rows (piece h hs D) (fun i => G i+G i) =
      (fun i => sheet (G i) (B i) (N i) (hs i) (D i)) := funext fun i => listed i
  rw [← he]
  refine SmallUniform.uniform_range _ hw (fadd hg hg) ?_ (piece_uniform hg hb hN hd h hs)
  intro i
  erw [he,sheet_count]
  exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (hs i))

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Transport
section

/-! Unitary transport from the variable-length word encoding onto the ordered two-word register. -/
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

open BitCircuit (width code Encoding)
open GridTensorCore (read)
open HaarLoops (States)
variable {e : 2^p*2^w = 2^(p+w)} {d : Bool} {z : Hot.Word (p+w) n}

open PulseRoutePlace (transport transport_ket)

def ordered (K p w : ℕ) := (transport (wires K p w).symm).toLinearIsometry

theorem ordered_ket (x : Pair p w K) : ordered K p w (ket (code x)) = ket (words x) := by
  change transport _ (ket (code x)) = _
  rw [transport_ket,Equiv.symm_symm,order]

theorem arbitrary {E : Site K K → Circuit (p+w+2)}
    (he : controlled E d z)
    (A₀ : Frame p w K k) (A₁ : Frame p w K l) (v : States k l (2^p) (2^w))
    (e : 2^p*2^w = 2^(p+w)) :
    run (Hot.batch (dataWires K K (p+w+1)) E (Hot.siteOrder K K))
      (ordered K p w (registerPair A₀ A₁ v)) =
      ordered K p w (registerPair A₀ A₁ (HaarPair.basisChange k l d
        (PairLibrary.matrixCast e (run (Hot.digitCircuit z))) v)) := by
  obtain ⟨_,_,C,_,hc⟩ := digit e false n
  obtain ⟨_,_,D,_,hd⟩ := digit e d n
  obtain ⟨A,_,ha⟩ := gate K (2*(2^p*2^w)) (C z)
  obtain ⟨B,_,hb⟩ := gate K (2*(2^p*2^w)) (D z)
  refine Eq.trans (Masked.full_action (ordered K p w) (both A B) _ ?_ _)
    (congrArg (ordered K p w) (change_pair A₀ A₁ (hc z) (hd z) ha hb v))
  intro x y
  obtain ⟨b,rfl⟩ := pair_full p w K x
  obtain ⟨s,rfl⟩ := pair_full p w K y
  erw [ordered_ket,ordered_ket,ket,ket,ket,ket,EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left]
  simp only [map_one,one_mul]
  exact pair_entry he (hc z) (hd z) ha hb b s

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Draw
section

/-! Build a pair of seed registers in order. The first bank starts blank and returns blank on every sample. -/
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

theorem seed_pos (hL : 240 ≤ L) (hu : 0 ≤ u) (D : ℕ) : 0 < seedSize L D u := by
  have hm : 0 < library.choices (bits L countPower D) :=
    lt_of_lt_of_le (by decide : 0 < 2) (library.choices_lower (bits_lower hL _ _))
  have hd : 0 < designCoefficient u := by
    have h := coefficient_lower u
    exact_mod_cast (show (0:ℝ) < (designCoefficient u:ℝ) by linarith)
  have hc : 0 < HaarFinalParam.cut L countPower := cut_pos hL _
  have ht : 0 < L := by omega
  unfold seedSize
  apply Nat.mul_pos _ hm
  unfold PairLibrary.length PairLibrary.steps accuracy
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) hm)
    (Nat.mul_pos (Nat.mul_pos hd hc) ht)

def double (C : Circuit a) := beside a C

theorem draw_sum [Fintype I] {C : Circuit a} {key : I → Bits a} {f : I → ℂ}
    (h : run C (ket (zeros a)) = ∑ i, f i • ket (key i)) :
    run (double C) (ket (zeros (a+a))) = ∑ i, f i • ket (branchKey key i) := by
  have he : slot (turn (flat a a)) (zeros a) (ket (zeros a)) = ket (zeros (a+a)) := by
    rw [slot_ket,pack_zero]
  rw [← he,double,beside,slot_run,h,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,slot_ket,pack_turn]
  rfl

def design (K b n : ℕ) (h : 0 < seed b n) (d : Bool) :=
  beside (dataSize K K (b+1)) (double (Hot.seeds n (library.choices b))) ++ sheet K b n h d

theorem design_length (K : ℕ) (h : 0 < seed b n) (d : Bool) :
    (design K b n h d).length = seed b n + (K+K)*(23*seed b n) := by
  rw [design,List.length_append,sheet_count,beside,double,beside,
    place_length,place_length,Hot.seeds_length]

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end
