import FourierSchur.CircuitPrimitives.PulseCompactPhysical
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.CircuitPrimitives.TwistFlatChart
import FourierSchur.CircuitPrimitives.CountPhase
import FourierSchur.PulseGeneration.Flag

-- Original Alphabet Hot Control
section

/-! # The actual one-hot controlled walk on the full seed register -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot
open Model Control DesignLocal
open RationalPair (library controlled controlled_action controlled_length)
open scoped Classical
variable {n m a b t : ℕ}

def trigger (e : Layout b 2 t) (q : Fin a) : Layout (b+a) 3 (t+a-1) :=
  promote (nest (flat b a) e) (bitLayout (flat t a (.inr q)))

set_option maxRecDepth 6000 in
theorem trigger_action (e : Layout b 2 t) (q : Fin a) (v : RationalPair.Label)
    (x : Space (b+a)) (c : Bits a) :
    split (flat b a) (run (Control.place (trigger e q) (controlled v)) x) c =
      if c q then extend e (RationalPair.gate v) (split (flat b a) x c)
      else split (flat b a) x c := by
  apply (split e).injective
  apply PiLp.ext
  intro u
  have h := promote_control (nest (flat b a) e) (bitLayout (flat t a (.inr q)))
    (RationalPair.gate v) true (controlled v) (fun ψ w => controlled_action v ψ w) x (pack (flat t a) c u)
  rw [← split_nest,trigger,h,bitLayout_index,
    pack_right,split_nest]
  split
  · rw [extend_block]
  · rfl

theorem trigger_data (e : Layout b 2 t) (q : Fin a) (j : Fin 2) :
    trigger e q (.inl (flat 2 1 (.inl j))) = flat b a (.inl (e (.inl j))) := by
  simp [trigger,promote,flat,nest]

theorem trigger_seed (e : Layout b 2 t) (q : Fin a) :
    trigger e q (.inl (flat 2 1 (.inr 0))) = flat b a (.inr q) := by
  simp [trigger,promote,flat,nest,bitLayout_index]

def pin (i : Fin n) (v : Fin m) := rows n m ⟨i,v⟩

theorem pin_value (i : Fin n) (v : Fin m) :
    (pin i v).val = v.val + m*i.val := rfl

theorem label_at (z : Fin n → Fin m) (i : Fin n) (v : Fin m) :
    label z (pin i v) = decide (v = z i) :=
  congrFun (read_label z i) v

abbrev Word (b n : ℕ) := Fin n → Fin (library.choices b)
abbrev width (b n : ℕ) := b+n*library.choices b

def edgeAt (v : Fin (library.choices b)) := (library.digitEquiv b).symm v

def piece (i : Fin n) (v : Fin (library.choices b)) : Circuit (width b n) :=
  Control.place (trigger (edge b (edgeAt v).1) (pin i v))
    (controlled (RationalPair.code.symm (edgeAt v).2))

theorem piece_length (i : Fin n) (v : Fin (library.choices b)) : (piece i v).length = 9 := by
  rw [piece,place_length,controlled_length]

theorem piece_action (i : Fin n) (v : Fin (library.choices b))
    (x : Space (width b n)) (z : Word b n) :
    split (flat b _) (run (piece i v) x) (label z) =
      if v = z i then (library.gateAt (edgeAt v)).act (split (flat b _) x (label z))
      else split (flat b _) x (label z) := by
  simp only [piece,trigger_action,label_at,decide_eq_true_eq]
  rfl

theorem pieces (i : Fin n) (l : List (Fin (library.choices b))) (hl : l.Nodup)
    (x : Space (width b n)) (z : Word b n) :
    split (flat b _) (run (l.flatMap (piece i)) x) (label z) =
      if z i ∈ l then (library.gateAt (edgeAt (z i))).act (split (flat b _) x (label z))
      else split (flat b _) x (label z) := by
  induction l generalizing x with
  | nil => simp [run]
  | cons v l ih =>
    obtain ⟨hv,hl⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons,run_append,ih hl,piece_action]
    by_cases h : v=z i
    · subst v; simp [hv]
    · simp [h,Ne.symm h]

def rowControl (b : ℕ) (i : Fin n) : Circuit (width b n) :=
  (List.finRange (library.choices b)).flatMap (piece i)

theorem row_action (i : Fin n) (x : Space (width b n)) (z : Word b n) :
    split (flat b _) (run (rowControl b i) x) (label z) =
      (library.gateAt (edgeAt (z i))).act (split (flat b _) x (label z)) := by
  rw [rowControl,pieces _ _ (List.nodup_finRange _),if_pos (List.mem_finRange _)]

def walk (b n : ℕ) : Circuit (width b n) :=
  (List.finRange n).reverse.flatMap (rowControl b)

theorem flat_length {X Y : Type} (l : List X) (c : X → List Y) (m : ℕ)
    (h : ∀ i, (c i).length = m) : (l.flatMap c).length = l.length*m := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,add_comm]

theorem walk_length (b n : ℕ) : (walk b n).length = n*(library.choices b*9) := by
  have h (i : Fin n) : (rowControl b i).length = library.choices b * 9 := by
    rw [rowControl,flat_length _ _ _ (piece_length i),List.length_finRange]
  rw [walk,flat_length _ _ _ h,List.length_reverse,List.length_finRange]

theorem walk_action (b n : ℕ) :
    Branches (label (n:=n) (m:=library.choices b)) (walk b n)
      (fun z => run (library.circuit (fun i => edgeAt (z i)))) := by
  intro x z
  dsimp only
  rw [walk,PairLibrary.circuit,List.ofFn_eq_map,← List.map_reverse]
  generalize (List.finRange n).reverse = l
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,List.map_cons,run_append,ih,row_action]
    rfl

end FourierSchur.OriginalAlphabet.Hot

end
end

-- Original Alphabet Comparison
section

/-! # Exact coherent threshold phase for the original-alphabet parity

Removing the least significant bit reduces the threshold to its ceiling
half. A single extra point phase is needed exactly at an odd boundary.
The construction needs no comparator work register.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model Control BinaryQFT NandCompiler
open scoped Classical
variable {n j s b : ℕ}

theorem threshold_point (n j : ℕ) (hn : 0 < n) :
    ∃ c : Circuit n, c.length ≤ 4*n^4 ∧
      ∀ (v : Space n) (x : Bits n), run c v x =
        if j % 2 = 1 ∧ number x = j then -v x else v x := by
  by_cases h : ∃ y : Bits n, j % 2 = 1 ∧ number y = j
  · obtain ⟨y,ho,hy⟩ := h
    obtain ⟨c,hc,he⟩ := MultiPhase.point_phase n hn y (-1) (by simp)
    refine ⟨c,hc,?_⟩
    intro v x
    rw [he,neg_one_mul]
    have hi : (j % 2 = 1 ∧ number x = j) ↔ x=y :=
      ⟨fun a => number_injective n (a.2.trans hy.symm),fun a => ⟨ho,a ▸ hy⟩⟩
    simp only [hi]
  · refine ⟨[],by simp,fun v x => ?_⟩
    rw [if_neg (fun hx => h ⟨x,hx⟩)]
    rfl

theorem threshold_step (x : Bits (n+1)) (j : ℕ) :
    (j ≤ number x ↔ (j+1)/2 ≤ number (fun i : Fin n => x i.succ) ∨
      j % 2 = 1 ∧ number x = j) ∧
    (j % 2 = 1 ∧ number x = j → ¬ (j+1)/2 ≤ number (fun i : Fin n => x i.succ)) := by
  rw [number_cons]
  cases x 0 <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem threshold_phase (n j : ℕ) (hj : 1 ≤ j) :
    ∃ c : Circuit n, c.length ≤ n*(4*n^4) ∧
      ∀ (v : Space n) (x : Bits n), run c v x = if j ≤ number x then -v x else v x := by
  induction n generalizing j with
  | zero =>
    refine ⟨[],by simp,fun v x => ?_⟩
    rw [if_neg (by rw [number]; omega)]
    rfl
  | succ n ih =>
    obtain ⟨c,hc,he⟩ := ih ((j+1)/2) (by omega)
    obtain ⟨a,e,hE⟩ := layout_exists (Fin.succEmb n)
    obtain ⟨p,hp,h⟩ := threshold_point (n+1) j (by omega)
    refine ⟨place e c ++ p,?_,?_⟩
    · rw [List.length_append,place_length,Nat.succ_mul n (4*(n+1)^4)]
      exact Nat.add_le_add (hc.trans (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)))) hp
    · intro v x
      have ht : (splitBits e x).2 = fun i : Fin n => x i.succ := by
        funext i
        rw [splitBits_active,hE]
        rfl
      have hv : split e v (splitBits e x).1 (splitBits e x).2 = v x := by
        rw [split_apply]
        exact congrArg v ((splitBits e).symm_apply_apply _)
      rw [run_append,h,run_place,extend_apply,he,hv,ht]
      obtain ⟨h₁,h₂⟩ := threshold_step x j
      by_cases hz : j % 2 = 1 ∧ number x = j
      · rw [if_pos hz,if_neg (h₂ hz),if_pos (h₁.mpr (.inr hz))]
      · rw [if_neg hz]
        simp only [h₁,hz,or_false]

theorem inside_val (h : j ≤ s) (i : Fin j) : (inside h i).val = i.val := by
  change i.val + s*0 = _
  simp

theorem inside_range (h : j ≤ s) (a : Fin (2*s)) :
    a ∈ Set.range (inside h) ↔ a.val < j := by
  constructor
  · rintro ⟨i,rfl⟩
    rw [inside_val]
    exact i.isLt
  · intro ha
    exact ⟨⟨a.val,ha⟩,Fin.ext (inside_val h _)⟩

theorem letterIndex_val (e : s = 2^b) (x : Bits (b+1)) :
    (letterIndex e x).val = number x := by
  subst s
  obtain ⟨⟨u,x⟩,rfl⟩ := (splitBits (flat b 1)).symm.surjective x
  change (letterIndex rfl (pack (flat b 1) u x)).val = number (pack (flat b 1) u x)
  rw [letterIndex_pack,MPSCoordinates.number_pair]
  rfl

theorem outside_phase (e : s = 2^b) (h : j ≤ s) (hj : 1 ≤ j) :
    ∃ c : Circuit (b+1), c.length ≤ (b+1)*(4*(b+1)^4) ∧
      ∀ (v : Space (b+1)) (x : Bits (b+1)),
        run c v x = sign (inside h) (letterIndex e x) * v x := by
  obtain ⟨c,hc,he⟩ := threshold_phase (b+1) j hj
  refine ⟨c,hc,fun v x => ?_⟩
  rw [he]
  simp only [sign,inside_range,letterIndex_val]
  by_cases ht : j ≤ number x <;> simp [ht,show (number x < j) ↔ ¬ j ≤ number x by omega]

end FourierSchur.OriginalAlphabet

end
end

-- Small Uniform Fold Check
section

/-! # Check every rectangular response block for the cover, predecessor and uniqueness rules -/
set_option autoImplicit false
set_option maxHeartbeats 217000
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

open SmallValid (Rule Comb combine)

theorem last_room (m n : ℕ) :
    area m n+1+(m+1)+3+(1+(m+1)) ≤ foldWidth m n := by
  unfold foldWidth foldRoom
  omega

def lastLayout (m n : ℕ) :=
  probeLayout (s:=area m n+1) (n:=m+1) le_rfl (last_room m n)

theorem before_last (m n : ℕ) (j : Fin (testWidth m)) :
    lastLayout m n (.inl j) ≠ wire (area m n) (foldRoom m n) := by
  intro e
  have he : (lastLayout m n (.inl j)).val = area m n := congrArg Fin.val e
  rw [lastLayout,probe_val,probeAddress] at he
  dsimp only at he
  split at he <;> omega

def lastCheck (m n : ℕ) :=
  copyBack (place (lastLayout m n) (blankTest m)) _
    (wire (area m n) (foldRoom m n)) (before_last m n (wire (m+1) (m+1)))

def foldCheck (b : Bool) (m n : ℕ) := checkRows b m n (m+1) ++ lastCheck m n

def foldAccept (b : Bool) (x : Bits (area m n)) :=
  SmallLayer.isWord (fun _ : Unit => zeros (m+1)) (failures b x)

theorem foldCheck_sets (b : Bool) (m n : ℕ) : Sets (foldAccept b) (foldCheck b m n) := by
  intro x
  obtain ⟨y,hy,h⟩ := checks_run b x le_rfl
  have hh : ∀ j, y (lastLayout m n (.inl (left (m+1) (1+(m+1)) j))) = failures b x j := by
    intro j
    have e : lastLayout m n (.inl (left (m+1) (1+(m+1)) j)) = resultBit n j :=
      Fin.ext (probe_input _ _ j)
    rw [e]
    exact h.2.2.1 j j.isLt
  have hz : ∀ j, y (lastLayout m n (.inl (right (m+1) (1+(m+1)) j))) = false := by
    intro j
    apply h.2.2.2
    rw [lastLayout,probe_work]
    omega
  have he := copyBack_test (blank_flag m) (lastLayout m n) _ (before_last m n) y
    (failures b x) hh hz
  rw [h.2.1,Bool.false_xor] at he
  rw [foldCheck,run_append,hy]
  refine ⟨_,he,?_⟩
  rw [Function.update_self]
  rfl

def unanimity : Rule → Bool
  | .unique => true
  | _ => false

theorem failed_iff (a : Rule) (x : Bits n) :
    failed (unanimity a) x = false ↔ Comb a x := by
  have he (b : Bool) : matchBits b x = true ↔ ∀ i, x i = b := by
    rw [matchBits,decide_eq_true_eq]
  have hf : matchBits false x = false ↔ ∃ i, x i = true := by
    rw [← Bool.not_eq_true,he]
    simp
  cases a
  · change (!matchBits true x) = false ↔ ∀ i, x i = true
    rw [Bool.not_eq_false',he]
  · exact hf
  · exact hf

def unpackRows (x : Bits (area m n)) : Fin (n+1) → Fin (m+1) → Bool :=
  fun j i => x (rowBit n i j)

theorem fold_semantics (a : Rule) (x : Bits (area m n)) :
    foldAccept (unanimity a) x = combine a (unpackRows x) := by
  apply Bool.eq_iff_iff.mpr
  rw [foldAccept,SmallBatch.word_iff,combine,decide_eq_true_eq]
  constructor
  · rintro ⟨_,he⟩ i
    exact (failed_iff a (x ∘ rowBit n i)).mp (congrFun he i).symm
  · intro h
    exact ⟨(),funext fun i => ((failed_iff a (x ∘ rowBit n i)).mpr (h i)).symm⟩

theorem merge_sets (a : Rule) (m n : ℕ) :
    Sets (fun x : Bits (area m n) => combine a (unpackRows x)) (foldCheck (unanimity a) m n) := by
  simp only [← fold_semantics]
  exact foldCheck_sets _ _ _

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Digital Wires
section

/-! # Exact wire and amplitude conventions on the entire grid register -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.PulseGrid
open Model PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open scoped Classical
variable {g r κ n : ℕ}

theorem grid_surj (g r κ : ℕ) :
    Function.Surjective (gridCode (g:=g) (r:=r) (κ:=κ)) := by
  suffices hb : Function.Bijective (gridCode (g:=g) (r:=r) (κ:=κ)) from hb.surjective
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨grid_inj g r κ,?_⟩
  simp [Bits,gridBits,ZMod.card,← pow_mul,Nat.mul_comm]

theorem cells_at (u : (Axis g r → ZMod (2^κ)) → Space n)
    (z : Axis g r → ZMod (2^κ)) (y : Bits n) :
    allCells u (Control.pack (Control.flat (gridBits g r κ) n) y (gridCode z)) = u z y := by
  rw [← GridFlagAux.pack_turn,← Control.split_pack]
  simp only [allCells,PulseCompact.join,TensorCall.controlled,one_smul,map_sum]
  have h {I : Type} [Fintype I] {a : ℕ} (v : I → Blocks n a) (t : Bits a) :
      (∑ i, v i) t = ∑ i, v i t :=
    map_sum (PiLp.proj 2 (𝕜:=ℂ) (fun _ : Bits a => Space n) t) v univ
  simp only [h,ShuffleLift.slot_block,(grid_inj g r κ).eq_iff]
  simp

def axisWires (κ : ℕ) (m : Axis g r) : Fin κ ↪ Fin (gridBits g r κ) :=
  ⟨fun j => loc (Axis g r) κ (m,j), fun _ _ h =>
    congrArg Prod.snd ((loc (Axis g r) κ).injective h)⟩

theorem grid_at (z : Axis g r → ZMod (2^κ)) (i : Axis g r) (j : Fin κ) :
    gridCode z (loc (Axis g r) κ (i,j)) = code ((toMod κ).symm (z i)) j :=
  code_loc (fun t => (toMod κ).symm (z t)) i j

theorem active_label (z : Axis g r → ZMod (2^κ)) (m : Axis g r) :
    BinaryQFT.label κ (splitBits (BinaryQFT.localLayout (axisWires κ m)) (gridCode z)).2 = z m := by
  have he : (splitBits (BinaryQFT.localLayout (axisWires κ m)) (gridCode z)).2 =
      code ((toMod κ).symm (z m)) := by
    funext j
    rw [splitBits_active,BinaryQFT.layout_active]
    exact grid_at z m j
  rw [he,CountCoordinates.binary,RingEquiv.apply_symm_apply]

theorem axis_replace (z : Axis g r → ZMod (2^κ)) (m : Axis g r) (x : Bits κ) :
    let e := BinaryQFT.localLayout (axisWires κ m)
    Control.pack e (splitBits e (gridCode z)).1 x =
      gridCode (Function.update z m (BinaryQFT.label κ x)) := by
  intro e
  apply (splitBits e).injective
  rw [Control.pack,Equiv.apply_symm_apply]
  apply Sigma.ext
  · funext j
    change (splitBits e (gridCode z)).1 j = _
    rw [splitBits_inactive,splitBits_inactive]
    obtain ⟨⟨i,k⟩,hi⟩ := (loc (Axis g r) κ).surjective (e (.inr j))
    have hn : i ≠ m := by
      intro hm
      subst i
      have hw : e (.inl k) = e (.inr j) := (BinaryQFT.layout_active (axisWires κ m) k).trans hi
      cases e.injective hw
    rw [← hi,grid_at,grid_at,Function.update_of_ne hn]
  · apply heq_of_eq
    apply (BinaryQFT.label κ).injective
    unfold e
    rw [active_label,Function.update_self]

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Hot Basis
section

/-! # A specified circuit for coherent basis changes on both words

The list of slots is in the computational wire order. Every slot uses
the same one-hot seed. The right hand slots are mirrored precisely in
the contraction case.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot
open Model Control GridTensorCore
open RationalPair (library)
open HaarPair (PairSpace basisChange)
open scoped Classical
variable {b n k l s : ℕ}

def siteOrder (k l : ℕ) : List (Site k l) :=
  (List.finRange (k+l)).map finSumFinEquiv.symm

theorem sites_nodup (k l : ℕ) : (siteOrder k l).Nodup :=
  (List.nodup_finRange _).map finSumFinEquiv.symm.injective

theorem sites_full (i : Site k l) : i ∈ siteOrder k l :=
  List.mem_map.mpr ⟨finSumFinEquiv i,List.mem_finRange _,finSumFinEquiv.symm_apply_apply i⟩

def digitCircuit (z : Word b n) := library.circuit (fun i => edgeAt (z i))

def localData (dual : Bool) (i : Site k l) (z : Word b n) :=
  plainLetter (oriented (onRight dual i) (digitCircuit z))

def data (k l : ℕ) (dual : Bool) (z : Word b n) :=
  batch (dataWires k l b) (fun i => localData dual i z) (siteOrder k l)

theorem data_action (k l : ℕ) (dual : Bool) (z : Word b n) :
    tensorAction k l dual (digitCircuit z) (data k l dual z) := by
  intro v
  rw [data,batch_action _ _ _ (sites_nodup _ _)]
  simp only [sites_full,if_true,localData]

abbrev total (k l b n : ℕ) := dataSize k l b + n*library.choices b

def atSite (b n : ℕ) (dual : Bool) (i : Site k l) : Circuit (total k l b n) :=
  place (QueryPhysical.wires (bankLayout (dataWires k l b) i) (n*library.choices b))
    (codedLetter (b:=b) (a:=n*library.choices b) (oriented (onRight dual i) (walk b n)))

def change (k l b n : ℕ) (dual : Bool) : Circuit (total k l b n) :=
  (siteOrder k l).flatMap (atSite b n dual)

theorem change_length (k l b n : ℕ) (dual : Bool) :
    (change k l b n dual).length = (k+l)*(n*(library.choices b*9)) := by
  have h (i : Site k l) : (atSite b n dual i).length = n*(library.choices b*9) := by
    rw [atSite,place_length,codedLetter,place_length,oriented_length,walk_length]
  rw [change,flat_length _ _ _ h,siteOrder,List.length_map,List.length_finRange]

theorem change_action (k l b n : ℕ) (dual : Bool) :
    Branches (label (n:=n) (m:=library.choices b)) (change k l b n dual)
      (fun z => run (data k l dual z)) := by
  intro x z
  dsimp only
  rw [change,data,batch]
  generalize siteOrder k l = p
  induction p generalizing x with
  | nil => rfl
  | cons i p ih =>
    have h := ((walk_action b n).orient (onRight dual i)).place (bankLayout (dataWires k l b) i)
    rw [List.flatMap_cons,List.flatMap_cons,run_append,run_append,ih,atSite,h,run_place]
    rfl

theorem basis_both (k l : ℕ) (dual : Bool) (e : s = 2^b) (z : Word b n)
    (v : PairSpace k l s) :
    let U := PairLibrary.matrixCast e (run (digitCircuit z))
    let input := register k l e label z
    run (change k l b n dual) (input v) = input (basisChange k l dual U v) ∧
    run (dagger (change k l b n dual)) (input v) = input (star (basisChange k l dual U) v) := by
  intro U input
  have he (x : PairSpace k l s) :
      run (change k l b n dual) (input x) = input (basisChange k l dual U x) := by
    unfold input register
    rw [(change_action k l b n dual).slot_run,
      tensor_physical e dual (digitCircuit z) (data k l dual z) (data_action k l dual z)]
  refine ⟨he _,?_⟩
  rw [run_dagger]
  apply (run (change k l b n dual)).injective
  rw [LinearIsometryEquiv.apply_symm_apply,he]
  have hu := unitary_of_inner _ (HaarPair.basisChange_inner (k:=k) (l:=l) dual U)
  exact congrArg input (DFunLike.congr_fun (Unitary.mul_star_self_of_mem hu) v).symm

end FourierSchur.OriginalAlphabet.Hot

end
end

-- Original Alphabet Parity Circuit
section

/-! # Digital parity and seed-dependent parity for the contraction average

A prefix comparison on each letter of word A implements the outside
count phase. Its conjugate by the shared walk circuit is precisely the
operator used between adjacent calls in the continuous construction.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model Control GridTensorCore HaarFinalParam
open PaddedPhysical (countPower)
open HaarPair (PairSpace)
open scoped Classical
variable {I : Type} {a b k l s j g r L d : ℕ}

def parityCost (k b : ℕ) := k*((b+1)*(4*(b+1)^4))

theorem parity_partial (l : ℕ) (e : s = 2^b) (h : j ≤ s) (hj : 1 ≤ j)
    (S : Finset (Fin k)) :
    ∃ c : Circuit (dataSize k l b), c.length ≤ parityCost S.card b ∧
      ∀ (v : Space (dataSize k l b)) (x : Bits (dataSize k l b)), run c v x =
        (∏ i ∈ S, sign (inside h) ((pairIndex k l e x).1 i)) * v x := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨[],by simp [parityCost],fun v x => ?_⟩
    rw [Finset.prod_empty,one_mul]
    rfl
  | @insert i S hi ih =>
    obtain ⟨c,hc,he⟩ := ih
    obtain ⟨p,hp,ht⟩ := outside_phase e h hj
    obtain ⟨t,f,hf⟩ := GridTensorCore.slot (dataWires k l b) (.inl i)
    refine ⟨c ++ place f p,?_,?_⟩
    · rw [List.length_append,place_length,parityCost,Finset.card_insert_of_notMem hi,Nat.succ_mul]
      exact Nat.add_le_add hc hp
    · intro v x
      have hx : (splitBits f x).2 = read (dataWires k l b) x (.inl i) := by
        funext u
        rw [splitBits_active,hf,read_at]
      have hv : split f (run c v) (splitBits f x).1 (splitBits f x).2 = run c v x := by
        rw [split_apply]
        exact congrArg (run c v) ((splitBits f).symm_apply_apply _)
      rw [run_append,run_place,extend_apply,ht,hv,hx,he,Finset.prod_insert hi,mul_assoc]
      rfl

theorem parity_circuit (k l : ℕ) (e : s = 2^b) (h : j ≤ s) (hj : 1 ≤ j) :
    ∃ c : Circuit (dataSize k l b), c.length ≤ parityCost k b ∧
      ∀ v : PairSpace k l s, run c (pairEncode k l e v.val) =
        pairEncode k l e (parity k l s (inside h) v).val := by
  obtain ⟨c,hc,he⟩ := parity_partial l e h hj (Finset.univ : Finset (Fin k))
  rw [Finset.card_univ,Fintype.card_fin] at hc
  refine ⟨c,hc,fun v => ?_⟩
  apply PiLp.ext
  intro x
  rw [he,pairEncode_apply,pairEncode_apply]
  obtain ⟨u,w⟩ := pairIndex k l e x
  exact (parity_read (inside h) v u w).symm

theorem parity_packets [Fintype I] (k l : ℕ) (e : s = 2^b) (h : j ≤ s) (hj : 1 ≤ j)
    (key : I → Bits a) :
    ∃ c : Circuit (dataSize k l b+a), c.length ≤ parityCost k b ∧
      ∀ v : I → PairSpace k l s, run c (packets e key v) =
        packets e key (fun z => parity k l s (inside h) (v z)) := by
  obtain ⟨c,hc,he⟩ := parity_circuit k l e h hj
  refine ⟨place (flat _ _) c,by rw [place_length]; exact hc,fun v => ?_⟩
  simp only [packets,register,map_sum,ShuffleLift.slot_run,he]

namespace PairLibrary
variable (G : PairLibrary)

theorem dressed_circuit (k l : ℕ) (e : g*r = 2^bits L countPower d)
    (h : j ≤ g*r) (hj : 1 ≤ j) (hL : 240 ≤ L) (a : ℝ) (q : ℕ) :
    let b := bits L countPower d
    let n := G.length L d a
    let key := G.seedBits e hL a q
    let D := G.sampler e hL a
    ∃ c : Circuit (dataSize k l b + seedWidth n (G.choices b) q),
      c.length ≤ parityCost k b + 2*((k+l)*G.controlCost b n q) ∧
      ∀ v : Fin D.n → PairSpace k l (g*r), run c (packets e key v) =
        packets e key (fun z => dressed (g:=g) (r:=r) k l h D z (v z)) := by
  intro b n key D
  obtain ⟨f,hf,hF⟩ := G.basis_circuit k l true e hL a q
  obtain ⟨p,hp,hP⟩ := parity_packets k l e h hj key
  refine ⟨dagger f ++ p ++ f,?_,fun v => ?_⟩
  · rw [List.length_append,List.length_append,add_comm _ p.length,add_assoc,
      add_comm (dagger f).length]
    exact Nat.add_le_add hp hf
  · rw [run_append,run_append,(hF v).2,hP,(hF _).1]
    rfl

end PairLibrary
end FourierSchur.OriginalAlphabet

end
end

-- Small Uniform Fold Check TM
section

/-! # Printing every physical row and the final signed result of a path-response batch -/
set_option autoImplicit false
set_option maxHeartbeats 195000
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

variable {v r j : ℕ → ℕ} {f : ℕ → Bool}

theorem area_fast (hr : Fast r) (hv : Fast v) : Fast (fun q => area (r q) (v q)) :=
  nprod (succ_fast.comp hr) (succ_fast.comp hv)

theorem foldRoom_fast (hr : Fast r) (hv : Fast v) : Fast (fun q => foldRoom (r q) (v q)) :=
  nplus (nplus hr (fast_const 8)) (max_fast hr hv)

theorem foldWidth_fast (hr : Fast r) (hv : Fast v) : Fast (fun q => foldWidth (r q) (v q)) :=
  nplus (area_fast hr hv) (nplus (fast_const 1) (foldRoom_fast hr hv))

theorem row_cost (b : Bool) (m n j : ℕ) :
    0 < (checkRow b m n j).length ∧ (checkRow b m n j).length ≤ 7+14*(n+1) := by
  rw [checkRow,probe_length]
  have h := failure_cost b n
  omega

theorem uniform_checkRow (hf : Fast f) (hr : Fast r) (hv : Fast v) (hj : Fast j) :
    Uniform parameters (fun q => foldWidth (r q) (v q))
      (fun q => checkRow (f q) (r q) (v q) (j q)) := by
  have hi := min_fast.comp (hj.pair hr)
  have hn := succ_fast.comp hv
  have hs := nprod hi hn
  have ho := nplus (succ_fast.comp (area_fast hr hv)) hi
  exact uniform_probe (uniform_failure hf hv) hs hn ho (foldWidth_fast hr hv)
    (fun q => row_field (v q) (item (r q) (j q))) (fun q => row_scratch (v q) (item (r q) (j q)))
    (fun q => resultBit (v q) (item (r q) (j q))) (fun q => bit_zone (v q) (item (r q) (j q))) ho

theorem uniform_checkRows (hf : Fast f) (hr : Fast r) (hv : Fast v) :
    Uniform parameters (fun q => foldWidth (r q) (v q))
      (fun q => checkRows (f q) (r q) (v q) (r q+1)) := by
  have h := uniform_checkRow (hf.comp TMPair.unpair.fst) (hr.comp TMPair.unpair.fst)
    (hv.comp TMPair.unpair.fst) TMPair.unpair.snd
  refine uniform_range (fun q => checkRow (f q) (r q) (v q)) (foldWidth_fast hr hv)
    (succ_fast.comp hr) ?_ h
  intro q
  have h' := row_count (checkRow (f q) (r q) (v q)) (List.range (r q+1))
    (fun _ _ => (row_cost _ _ _ _).1)
  rwa [List.length_range] at h'

theorem uniform_lastCheck (hr : Fast r) (hv : Fast v) :
    Uniform parameters (fun q => foldWidth (r q) (v q))
      (fun q => lastCheck (r q) (v q)) := by
  have ha := area_fast hr hv
  have hs := succ_fast.comp ha
  have hm := succ_fast.comp hr
  have hn := nplus hs hm
  have hw := foldWidth_fast hr hv
  have hp := uniform_probed (uniform_reindex uniform_blankTest hr) hs hm hn hw
    (fun _ => le_rfl) (fun q => last_room (r q) (v q))
  have ht : Fast (fun q => (lastLayout (r q) (v q)
      (.inl (wire (r q+1) (r q+1)))).val) := by
    simp only [lastLayout,probe_flag]
    exact nplus hn (fast_const 3)
  exact uniform_copyBack (j:=fun q => wire (area (r q) (v q)) (foldRoom (r q) (v q))) hp hw ht ha
    (fun q => before_last (r q) (v q) (wire _ _))

theorem uniform_foldCheck (hf : Fast f) (hr : Fast r) (hv : Fast v) :
    Uniform parameters (fun q => foldWidth (r q) (v q))
      (fun q => foldCheck (f q) (r q) (v q)) :=
  TMAdjoint.uniform_append (uniform_checkRows hf hr hv) (uniform_lastCheck hr hv)

theorem foldCheck_cost (b : Bool) (m n : ℕ) : (foldCheck b m n).length ≤ 38*area m n := by
  have hh (j : ℕ) : (checkRows b m n j).length ≤ j*(7+14*(n+1)) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      rw [checkRows,List.range_succ,List.flatMap_append,List.flatMap_singleton,
        List.length_append,← checkRows,Nat.succ_mul]
      exact Nat.add_le_add ih (row_cost _ _ _ _).2
  rw [foldCheck,List.length_append,lastCheck,copyBack_length,place_length,test_length,area]
  exact (Nat.add_le_add_right (hh (m+1)) _).trans (by nlinarith)

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Digital Axis
section

/-! # A centered Fourier transform on one selected coordinate -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.PulseGrid
open Model PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open scoped Classical
variable {g r κ n : ℕ}

def centered : (κ : ℕ) → Circuit κ
  | 0 => []
  | p+1 => BinaryQFT.gridTransform p

theorem centered_entry (hκ : 0 < κ) (x y : Bits κ) :
    Generation.entry κ (run (centered κ)) y x =
      Grid.gridDFT (BinaryQFT.label κ y) (BinaryQFT.label κ x) := by
  cases κ with
  | zero => omega
  | succ p => exact BinaryQFT.grid_entry p x y

theorem centered_length (κ : ℕ) : (centered κ).length ≤ κ^2 + 3*κ + 2 := by
  cases κ with
  | zero => simp [centered]
  | succ p => exact BinaryQFT.grid_cost p

def axisCircuit (κ : ℕ) (m : Axis g r) : Circuit (gridBits g r κ) :=
  Control.place (BinaryQFT.localLayout (axisWires κ m)) (centered κ)

theorem axis_at (hκ : 0 < κ) (m : Axis g r) (u : Space (gridBits g r κ))
    (z : Axis g r → ZMod (2^κ)) :
    run (axisCircuit κ m) u (gridCode z) =
      ∑ j, Grid.gridDFT (z m) j * u (gridCode (Function.update z m j)) := by
  rw [axisCircuit,Control.run_place,extend_apply,BinaryQFT.run_at]
  apply Fintype.sum_equiv (BinaryQFT.label κ)
  intro x
  rw [centered_entry hκ,active_label,Control.split_pack,axis_replace]

theorem axis_eval {M V : Type} [Fintype M] [DecidableEq M]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {N : ℕ} [NeZero N] (m : M) (u : SamplesOn M N V) (z : M → ZMod N) :
    axisDFT N V m u z = ∑ j, Grid.gridDFT (z m) j • u (Function.update z m j) := by
  let w : Off m → ZMod N := fun i => z i
  have hw (j : ZMod N) : PulseGrid.join m j w = Function.update z m j := by
    funext i
    by_cases h : i = m
    · subst i; rw [join_self,Function.update_self]
    rw [Function.update_of_ne h]
    exact join_off m j w ⟨i,h⟩
  have he : PulseGrid.join m (z m) w = z := by rw [hw,Function.update_eq_self]
  conv_lhs => rw [← he]
  rw [← pack_apply,pack_axis]
  change (GridOperators.applyKernel Grid.gridDFT (pack N V m u)) (z m) w = _
  rw [GridOperators.applyKernel_eval]
  have hsum (v : ZMod N → SamplesOn (Off m) N V) :
      (∑ j, v j) w = ∑ j, v j w :=
    map_sum (PiLp.proj 2 (𝕜:=ℂ) (fun _ : Off m → ZMod N => V) w) v univ
  simp only [hsum,PiLp.smul_apply,pack_apply,hw]

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Site Tape
section

/-! # Tape addresses of one coherent basis change -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot
open Model Model.Generation Control SmallEraseTM
open RationalPair (library controlled Renders)
open scoped Classical
variable {b n k l a r t p : ℕ}

theorem stream_nested (e : Layout n b a) (f : Layout b k r) (c : Circuit k) {T : Tape}
    (h : Stream p (place (nest e f) c) T) : Stream p (place e (place f c)) T := by
  obtain ⟨ts,hs,rfl⟩ := h
  refine ⟨ts,?_,rfl⟩
  induction c generalizing ts with
  | nil => exact hs
  | cons g c ih =>
    cases hs with
    | cons hg htail =>
      apply List.Forall₂.cons _ (ih _ htail)
      exact hg

theorem orient_place (e : Layout n b a) (d : Bool) (c : Circuit b) :
    oriented d (place e c) = place e (oriented d c) := by
  cases d
  · rfl
  · simp only [oriented,if_true,place,List.map_map]
    rfl

theorem wires_left (e : Layout n b a) (i : Fin b) :
    QueryPhysical.wires e r (.inl (flat b r (.inl i))) = flat n r (.inl (e (.inl i))) := by
  simp [QueryPhysical.wires,promote,nest,flat]

theorem wires_right (e : Layout n b a) (i : Fin r) :
    QueryPhysical.wires e r (.inl (flat b r (.inr i))) = flat n r (.inr i) := by
  simp [QueryPhysical.wires,promote,nest,flat,GridFlagAux.turn]

def siteBlock (b n : ℕ) (i : Site k l) :=
  nest (QueryPhysical.wires (bankLayout (dataWires k l b) i) (n*library.choices b))
    (QueryPhysical.wires (flat b 1) (n*library.choices b))

theorem site_data (i : Site k l) (j : Fin b) :
    (siteBlock b n i (.inl (flat b _ (.inl j)))).val =
      j.val+(b+1)*(finSumFinEquiv i).val := by
  unfold siteBlock
  change (QueryPhysical.wires (bankLayout (dataWires k l b) i) _
    (.inl (QueryPhysical.wires (flat b 1) _ (.inl (flat b _ (.inl j)))))).val = _
  rw [wires_left,wires_left,bankLayout_at]
  rfl

theorem site_seed (i : Site k l) (j : Fin (n*library.choices b)) :
    (siteBlock b n i (.inl (flat b _ (.inr j)))).val = dataSize k l b + j.val := by
  unfold siteBlock
  change (QueryPhysical.wires (bankLayout (dataWires k l b) i) _
    (.inl (QueryPhysical.wires (flat b 1) _ (.inl (flat b _ (.inr j)))))).val = _
  rw [wires_right,wires_right]
  rfl

def ports (off edge control : ℕ) (p : Fin 3) :=
  if p.val = 2 then control else edge+p.val+off

def tripleLayout (i : Site k l) (j : Fin n) (v : Fin (library.choices b)) :=
  nest (siteBlock b n i) (trigger (DesignLocal.edge b (edgeAt v).1) (pin j v))

theorem ports_correct (i : Site k l) (j : Fin n) (v : Fin (library.choices b)) :
    (fun r => (tripleLayout i j v (.inl r)).val) =
      ports ((b+1)*(finSumFinEquiv i).val) (v.val / 64)
        (dataSize k l b + (v.val + library.choices b*j.val)) := by
  funext r
  obtain ⟨d,rfl⟩ := (flat 2 1).surjective r
  cases d with
  | inl d =>
    change (siteBlock b n i (.inl (trigger (DesignLocal.edge b (edgeAt v).1) (pin j v)
      (.inl (flat 2 1 (.inl d)))))).val = _
    rw [trigger_data,site_data,DesignLocal.edge_val]
    have h : (flat 2 1 (.inl d)).val ≠ 2 := d.isLt.ne
    rw [ports,if_neg h]
    rfl
  | inr d =>
    rw [Subsingleton.elim d 0]
    change (siteBlock b n i (.inl (trigger (DesignLocal.edge b (edgeAt v).1) (pin j v)
      (.inl (flat 2 1 (.inr 0)))))).val = _
    rw [trigger_seed,site_seed,pin_value]
    rfl

def smallBlock (d : Bool) (v : Fin (library.count+1)) :=
  oriented d (controlled (RationalPair.code.symm v))

abbrev Writer := Bool → Fin (library.count+1) → (Fin 3 → ℕ) → ℕ → Tape

def Sound (F : Writer) := ∀ d v, Renders (smallBlock d v) (F d v)

theorem writer_exists : ∃ F, Sound F := by
  have h (d : Bool) (v : Fin (library.count+1)) := RationalPair.render_exists (smallBlock d v)
    ((RationalPair.supplied_controlled _).orient d)
  choose F hF using h
  exact ⟨F,hF⟩

def pieceTape (F : Writer) (d : Bool) (b size i j v p : ℕ) :=
  F d (WalkPrinter.choice v)
    (ports ((b+1)*i) (v/64) (size+(v+library.choices b*j))) p

theorem piece_stream {F : Writer} (hf : Sound F) (d : Bool) (i : Site k l) (j : Fin n)
    (v : Fin (library.choices b)) (p : ℕ) :
    Stream p (place (siteBlock b n i) (oriented d (piece j v)))
      (pieceTape F d b (dataSize k l b) (finSumFinEquiv i).val j.val v.val p) := by
  rw [piece,orient_place]
  apply stream_nested
  have h := (hf d (edgeAt v).2).2 (tripleLayout i j v) p
  rw [ports_correct] at h
  exact h

end FourierSchur.OriginalAlphabet.Hot

end
end

-- Original Alphabet Hot Design
section

/-! # The exact sampler of Lemma 7.3 on the one-hot encoding

The same physical ordered word prepares each basis-change branch and
its adjoint. The full probability amplitudes are prepared exactly.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot
open Model Control HaarFinalParam
open PaddedPhysical (countPower)
open HaarPair (PairSpace basisChange)
open RationalPair (library)
open scoped Classical
variable {L d s b n m k l : ℕ}

def seeds (n : ℕ) : (m : ℕ) → Circuit (n*m)
  | 0 => []
  | u+1 => seed n u

theorem seeds_length (n m : ℕ) : (seeds n m).length = n*m := by
  cases m
  · simp [seeds]
  · exact seed_length _ _

theorem seeds_action (n m : ℕ) (hm : 0 < m) :
    run (seeds n m) (NandCompiler.ket (NandCompiler.zeros _)) =
      ∑ z : Fin n → Fin m, (mass m)⁻¹ ^ n • NandCompiler.ket (label z) := by
  cases m
  · omega
  · exact seed_action _ _

def key (e : s = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ) :=
  label ∘ library.sampleDigits e hL a

theorem key_injective (e : s = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ) :
    Function.Injective (key e hL a) :=
  (label_injective _ _).comp (library.sampleDigits e hL a).injective

theorem weight (e : s = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ)
    (z : Fin (library.sampler e hL a).n) :
    (Real.sqrt ((library.sampler e hL a).p z) : ℂ) =
      (mass (library.choices (bits L countPower d)))⁻¹ ^ library.length L d a := by
  have hs (m n : ℕ) : Real.sqrt ((m : ℝ)^n) = (Real.sqrt m)^n := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),← pow_mul,mul_comm,pow_mul,
      Real.sq_sqrt (by positivity)]
  rw [library.sampler_weight,library.sampler_size,Nat.cast_pow,Real.sqrt_inv,hs,
    Complex.ofReal_inv,Complex.ofReal_pow,inv_pow]
  rfl

theorem exact_seed (e : s = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ) :
    let n := library.length L d a
    let m := library.choices (bits L countPower d)
    let D := library.sampler e hL a
    run (seeds n m) (NandCompiler.ket (NandCompiler.zeros _)) =
      ∑ z : Fin D.n, (Real.sqrt (D.p z) : ℂ) • NandCompiler.ket (key e hL a z) := by
  intro n m D
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 2)
    (library.choices_lower (bits_lower hL _ _))
  rw [seeds_action _ _ hm]
  symm
  apply Fintype.sum_equiv (library.sampleDigits e hL a)
  intro z
  rw [show (Real.sqrt (D.p z) : ℂ) = _ from weight e hL a z]
  rfl

theorem branch_matrix (e : s = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ)
    (z : Fin (library.sampler e hL a).n) :
    PairLibrary.matrixCast e (run (digitCircuit (library.sampleDigits e hL a z))) =
      (library.sampler e hL a).U z := by
  rw [library.sampler_run,digitCircuit]
  have hz : (fun i => edgeAt (library.sampleDigits e hL a z i)) = library.sampleWord e hL a z :=
    funext (library.sampler_digits e hL a z)
  rw [hz]

theorem exact_basis (k l : ℕ) (dual : Bool) (e : s = 2^bits L countPower d)
    (hL : 240 ≤ L) (a : ℝ) :
    let b := bits L countPower d
    let n := library.length L d a
    let D := library.sampler e hL a
    let c := change k l b n dual
    ∀ v : Fin D.n → PairSpace k l s,
      run c (packets e (key e hL a) v) = packets e (key e hL a)
        (fun z => basisChange k l dual (D.U z) (v z)) ∧
      run (dagger c) (packets e (key e hL a) v) = packets e (key e hL a)
        (fun z => star (basisChange k l dual (D.U z)) (v z)) := by
  intro b n D c v
  have he (z : Fin D.n) := basis_both k l dual e (library.sampleDigits e hL a z) (v z)
  simp only [branch_matrix e hL a] at he
  unfold packets
  rw [map_sum,map_sum]
  exact ⟨Finset.sum_congr rfl (fun z _ => (he z).1),
    Finset.sum_congr rfl (fun z _ => (he z).2)⟩

def preludeGates (k l b n : ℕ) (d : Bool) : Circuit (total k l b n) :=
  place (GridFlagAux.turn (flat (dataSize k l b) _)) (seeds n (library.choices b)) ++
  change k l b n d

theorem prelude_length (k l b n : ℕ) (dual : Bool) :
    (preludeGates k l b n dual).length =
      n*library.choices b + (k+l)*(n*(library.choices b*9)) := by
  rw [preludeGates,List.length_append,place_length,seeds_length,change_length]

theorem prelude_action (k l : ℕ) (dual : Bool) (e : s = 2^bits L countPower d)
    (hL : 240 ≤ L) (a : ℝ) (v : PairSpace k l s) :
    let b := bits L countPower d
    let n := library.length L d a
    let D := library.sampler e hL a
    let x := clean _ (n*library.choices b) (pairEncode k l e v.val)
    let y := packets e (key e hL a) (seededData dual D v)
    let c := preludeGates k l b n dual
    run c x = y ∧ run (dagger c) y = x := by
  intro b n D x y c
  have he : run c x = y := by
    unfold c x preludeGates
    rw [run_append,← withSeed_clean,withSeed_run,exact_seed e hL a,withSeed_packets,
      (exact_basis k l dual e hL a _).1]
    rfl
  exact ⟨he,by rw [← he,run_dagger,LinearIsometryEquiv.symm_apply_apply]⟩

end FourierSchur.OriginalAlphabet.Hot

end
end

-- Small Uniform Response
section

/-! # Enumerate the seven tableau tests and their blocks by Euclidean division -/
set_option autoImplicit false
set_option maxHeartbeats 197000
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

open SmallValid (Test Rule mode Pass read side combine result decode Raw accepted tests chunks
  spanSize blocks)
open Tableaux (FourierLabel)

def ruleOf (j : ℕ) : Test :=
  if j = 0 then none else
  if j = 1 then some (false,none) else
  if j = 2 then some (true,none) else
  if j = 3 then some (false,some false) else
  if j = 4 then some (false,some true) else
  if j = 5 then some (true,some false) else some (true,some true)

theorem rule_cover (a : Test) : ∃ j < 7, ruleOf j = a := by
  rcases a with _|⟨(_|_),(_|(_|_))⟩
  · exact ⟨0,by decide,rfl⟩
  · exact ⟨1,by decide,rfl⟩
  · exact ⟨3,by decide,rfl⟩
  · exact ⟨4,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨5,by decide,rfl⟩
  · exact ⟨6,by decide,rfl⟩

def ruleAt (i : ℕ) := ruleOf (i%7)
def ruleBit (i : ℕ) := unanimity (mode (ruleAt i))

theorem ruleBit_fast : Fast ruleBit := by
  have e (i : ℕ) :
      ruleBit i = if i%7=1 then true else decide (i%7=2) := by
    have hi : i%7 < 7 := Nat.mod_lt _ (by decide)
    unfold ruleBit ruleAt
    generalize i%7 = j at hi ⊢
    interval_cases j <;> rfl
  rw [funext e]
  have h := TMDiv.nat_mod.comp ((fast_id (α:=ℕ)).pair (fast_const 7))
  exact A2TM.choose (EffectiveLibraryBinary.nat_eq.comp (h.pair (fast_const 1))) (fast_const true)
    (EffectiveLibraryBinary.nat_eq.comp (h.pair (fast_const 2)))

def chunkAt (r i : ℕ) : Fin (r+1) := ⟨min (i/7) r,by omega⟩

theorem chunkAt_fast {u v : ℕ → ℕ} (hu : Fast u) (hv : Fast v) :
    Fast (fun q => (chunkAt (u q) (v q)).val) := by
  change Fast (fun q => min (v q/7) (u q))
  have hd := fast_two (f:=fun a b => a/b) TMDiv.nat_div hv (fast_const 7)
  exact fast_two (f:=min) min_fast hd hu

theorem schedule_covers (a : Test) (b : Fin (n+1)) :
    ∃ i : Fin (7*(n+1)), ruleAt i.val = a ∧ chunkAt n i.val = b := by
  obtain ⟨v,hv,he⟩ := rule_cover a
  let i : Fin (7*(n+1)) := ⟨7*b.val+v,by omega⟩
  have hi : i.val = 7*b.val+v := rfl
  refine ⟨i,?_,Fin.ext ?_⟩
  · rw [ruleAt,show i.val%7 = v by omega,he]
  · change min (i.val/7) n = b.val
    omega

def packedRows (f : Fin (n+1) → Fin (m+1) → Bool) : Bits (area m n) :=
  fun i => f (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).1

theorem unpack_packed (f : Fin (n+1) → Fin (m+1) → Bool) :
    unpackRows (packedRows f) = f := by
  funext j i
  have he : rowBit n i j = finProdFinEquiv (i,j)  := by
    apply Fin.ext
    change i.val*(n+1)+j.val = j.val+(n+1)*i.val
    ring
  rw [unpackRows,packedRows,he,Equiv.symm_apply_apply]

def responsesAt (c : SmallValid.Chunks k (n+1) (m+1)) (i : ℕ) (z : Raw k) :
    Fin (n+1) → Fin (m+1) → Bool :=
  let a := ruleAt i
  result c (mode a) (SmallValid.decode (read (side false a) z)) (SmallValid.decode (read (side true a) z)) (chunkAt n i)

def responseFlag (c : SmallValid.Chunks k (n+1) (m+1)) (i : ℕ) (z : Raw k) :=
  foldAccept (ruleBit i) (packedRows (responsesAt c i z))

theorem response_iff (c : SmallValid.Chunks k (n+1) (m+1)) (i : ℕ) (z : Raw k) :
    responseFlag c i z = true ↔ ∀ a, SmallValid.Comb (mode (ruleAt i))
      (fun j => responsesAt c i z j a) := by
  rw [responseFlag,ruleBit,fold_semantics,unpack_packed,combine,decide_eq_true_eq]

theorem response_valid (c : SmallValid.Chunks k (n+1) (m+1)) (hc : SmallValid.Covers c) (z : Raw k) :
    (∀ i : Fin (7*(n+1)), responseFlag c i.val z = true) ↔
      ∃ L : FourierLabel k, BitCircuit.code (SmallValid.label L) = BitCircuit.code z := by
  rw [← SmallValid.accepted_iff,← SmallValid.tests_iff c hc]
  constructor
  · intro h a b
    obtain ⟨i,hi,hb⟩ := schedule_covers a b
    have ht := (response_iff c i.val z).mp (h i)
    simp only [responsesAt,hi,hb] at ht
    exact ht
  · intro h i
    exact (response_iff c i.val z).mpr (h (ruleAt i.val) (chunkAt n i.val))

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Digital Circuit
section

/-! # Exact DFT and adjoint on all grid labels beside arbitrary coherent data -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.PulseGrid
open Model PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open scoped Classical
variable {g r κ n : ℕ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def onGrid (g r κ : ℕ) (J : V →ₗᵢ[ℂ] Space n) :
    SamplesOn (Axis g r) (2^κ) V →ₗᵢ[ℂ] Space (gridBits g r κ + n) where
  toFun v := allCells (κ:=κ) (fun z => J (v z))
  map_add' x y := by
    simp only [allCells,PulseCompact.join,TensorCall.controlled,PiLp.add_apply,one_smul,
      map_add,sum_add_distrib]
  map_smul' c x := by
    simp only [allCells,PulseCompact.join,TensorCall.controlled,PiLp.smul_apply,one_smul,
      map_smul,RingHom.id_apply,smul_sum]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖PulseCompact.join (gridCode (κ:=κ)) (fun z => J (x z))‖^2 = ‖x‖^2
    rw [join_mass _ (grid_inj g r κ),PiLp.norm_sq_eq_of_L2]
    simp only [LinearIsometry.norm_map]

def gridSequence (κ : ℕ) : List (Axis g r) → Circuit (gridBits g r κ)
  | [] => []
  | m :: ms => gridSequence κ ms ++ axisCircuit κ m

theorem sequence_at (hκ : 0 < κ) (ms : List (Axis g r)) (J : V →ₗᵢ[ℂ] Space n)
    (u : SamplesOn (Axis g r) (2^κ) V) (y : Bits n) (w : Space (gridBits g r κ))
    (hw : ∀ z, w (gridCode z) = J (u z) y) (z : Axis g r → ZMod (2^κ)) :
    run (gridSequence κ ms) w (gridCode z) = J (gridDFTList (2^κ) V ms u z) y := by
  induction ms generalizing z with
  | nil => exact hw z
  | cons m ms ih =>
    rw [gridSequence,run_append,axis_at hκ]
    change _ = J (axisDFT (2^κ) V m (gridDFTList (2^κ) V ms u) z) y
    rw [axis_eval,map_sum,BinaryQFT.sum_at]
    apply sum_congr rfl
    intro j _
    rw [ih,map_smul,PiLp.smul_apply,smul_eq_mul]

def forwardCircuit (κ n : ℕ) (ms : List (Axis g r)) : Circuit (gridBits g r κ + n) :=
  Control.place (Control.flat (gridBits g r κ) n) (gridSequence κ ms)

theorem forward_exact (hκ : 0 < κ) (ms : List (Axis g r)) (J : V →ₗᵢ[ℂ] Space n)
    (u : SamplesOn (Axis g r) (2^κ) V) :
    run (forwardCircuit κ n ms) (onGrid g r κ J u) =
      onGrid g r κ J (gridDFTList (2^κ) V ms u) := by
  apply (split (Control.flat (gridBits g r κ) n)).injective
  apply PiLp.ext
  intro y
  rw [forwardCircuit,Control.place_run]
  apply PiLp.ext
  intro b
  obtain ⟨z,rfl⟩ := grid_surj g r κ b
  rw [Control.split_pack]
  change _ = allCells _ _
  rw [cells_at]
  refine sequence_at hκ ms J u y _ ?_ z
  intro j
  rw [Control.split_pack]
  exact cells_at (fun i => J (u i)) j y

def switchCircuit (κ n : ℕ) (ms : List (Axis g r)) (q q' : Bool) :
    Circuit (gridBits g r κ + n) :=
  if q = q' then [] else if q' then forwardCircuit κ n ms else dagger (forwardCircuit κ n ms)

theorem switch_exact (hκ : 0 < κ) (ms : List (Axis g r)) (J : V →ₗᵢ[ℂ] Space n)
    (q q' : Bool) (u : SamplesOn (Axis g r) (2^κ) V) :
    run (switchCircuit κ n ms q q') (onGrid g r κ J u) =
      onGrid g r κ J (switch (gridDFTList (2^κ) V ms) q q' u) := by
  unfold switchCircuit switch
  split_ifs
  · rfl
  · exact forward_exact hκ ms J u
  rw [run_dagger]
  apply (run (forwardCircuit κ n ms)).injective
  rw [LinearIsometryEquiv.apply_symm_apply,forward_exact hκ,LinearIsometryEquiv.apply_symm_apply]

theorem allCells_switch (hκ : 0 < κ) (ms : List (Axis g r)) (q q' : Bool)
    (u : SamplesOn (Axis g r) (2^κ) (Space n)) :
    run (switchCircuit κ n ms q q') (allCells fun z => u z) =
      allCells (fun z => switch (gridDFTList (2^κ) (Space n) ms) q q' u z) :=
  switch_exact hκ ms (LinearIsometry.id (R:=ℂ) (E:=Space n)) q q' u

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Basis Tape
section

/-! # All gate records for the ordered coherent basis program -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot
open Model Model.Generation Control SmallEraseTM
open RationalPair (library)
variable {b n m k l a p : ℕ} {F : Writer}

theorem stream_list {I : Type} (l : List I) (c : I → Circuit m) (f : I → Tape)
    (h : ∀ i, Stream p (c i) (f i)) :
    Stream p (l.flatMap c) (l.flatMap f) := by
  induction l with
  | nil => exact Stream.empty _ _
  | cons i l ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact Stream.append (h i) ih

theorem stream_range (c : Fin n → Circuit m) (f : ℕ → Tape)
    (h : ∀ i, Stream p (c i) (f i.val)) :
    Stream p ((List.finRange n).flatMap c) ((List.range n).flatMap f) := by
  have hr : (List.finRange n).map Fin.val = List.range n := by apply List.ext_getElem <;> simp
  rw [← hr,List.flatMap_map]
  exact stream_list _ _ _ h

theorem stream_reverse (c : Fin n → Circuit m) (f : ℕ → Tape)
    (h : ∀ i, Stream p (c i) (f i.val)) :
    Stream p ((List.finRange n).reverse.flatMap c) ((List.range n).flatMap (fun i => f (n-1-i))) := by
  rw [List.finRange_reverse,List.flatMap_map]
  apply stream_range
  intro i
  rw [show n-1-i.val = i.rev.val by rw [Fin.val_rev]; omega]
  exact h _

theorem place_flatMap {I : Type} (e : Layout m b a) (d : Bool) (c : I → Circuit b)
    (l : List I) :
    place e (oriented d (l.flatMap c)) = l.flatMap (fun i => place e (oriented d (c i))) := by
  cases d <;> simp only [oriented,Bool.false_eq_true,if_false,if_true,place,List.map_flatMap]

def rowProgram (F : Writer) (d : Bool) (b size i j p : ℕ) :=
  (List.range (library.choices b)).flatMap (fun v => pieceTape F d b size i j v p)

def siteTape (F : Writer) (d : Bool) (b n size i p : ℕ) :=
  (List.range n).flatMap (fun j => rowProgram F d b size i (n-1-j) p)

theorem site_stream (hf : Sound F) (b n : ℕ) (dual : Bool) (i : Site k l) (p : ℕ) :
    Stream p (atSite b n dual i)
      (siteTape F (onRight dual i) b n (dataSize k l b) (finSumFinEquiv i).val p) := by
  rw [atSite,codedLetter]
  apply stream_nested
  rw [walk,place_flatMap,siteTape]
  apply stream_reverse _ (fun j =>
    rowProgram F (onRight dual i) b (dataSize k l b) (finSumFinEquiv i).val j p)
  intro j
  rw [rowControl,place_flatMap,rowProgram]
  apply stream_range
  exact fun v => piece_stream hf _ i j v p

def side (k i : ℕ) (d : Bool) : Bool := if i < k then false else d

theorem side_eq (i : Site k l) (d : Bool) :
    side k (finSumFinEquiv i).val d = onRight d i := by
  cases i with
  | inl j => simp [side,j.isLt,onRight]
  | inr j => simp [side,onRight]

def basisTape (F : Writer) (k l b n : ℕ) (d : Bool) (p : ℕ) :=
  (List.range (k+l)).flatMap (fun i => siteTape F (side k i d) b n (dataSize k l b) i p)

theorem basis_stream (hf : Sound F) (k l b n : ℕ) (d : Bool) (p : ℕ) :
    Stream p (change k l b n d) (basisTape F k l b n d p) := by
  rw [change,siteOrder,List.flatMap_map,basisTape]
  apply stream_range
  intro i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  rw [Equiv.symm_apply_apply,side_eq]
  exact site_stream hf _ _ _ _ _

end FourierSchur.OriginalAlphabet.Hot

end
end

-- Small Uniform Response Action
section

/-! # From outputs of the chunk lookups to both valid Young paths and the common shape -/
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

open SmallValid (Rule Raw chunks blocks spanSize)
open Tableaux (FourierLabel)

def subRows (k : ℕ) := spanSize k - 1
def subCols (k : ℕ) := blocks k - 1

theorem subRows_eq (k : ℕ) : subRows k + 1 = spanSize k := Nat.sub_add_cancel (SmallValid.span_pos k)
theorem subCols_eq (k : ℕ) : subCols k + 1 = blocks k := Nat.sub_add_cancel (SmallValid.blocks_pos k)

theorem subRows_fast : Fast subRows := fast_two (f:=Nat.sub) nat_sub span_fast (fast_const 1)
theorem subCols_fast : Fast subCols := fast_two (f:=Nat.sub) nat_sub blocks_fast (fast_const 1)

def blocksOf (hk : 0 < k) : SmallValid.Chunks k (subCols k+1) (subRows k+1) :=
  fun a b => chunks hk (Fin.cast (subCols_eq k) a) (Fin.cast (subRows_eq k) b)

theorem blocks_covering (hk : 0 < k) : SmallValid.Covers (blocksOf hk) := by
  intro j
  obtain ⟨a,b,h⟩ := SmallValid.covering hk j
  refine ⟨Fin.cast (subCols_eq k).symm a,Fin.cast (subRows_eq k).symm b,?_⟩
  simpa only [blocksOf,Fin.cast_cast,Fin.cast_eq_self] using h

def mergeRows (k i : ℕ) := foldCheck (ruleBit i) (subRows k) (subCols k)
def mergeWidth (k : ℕ) := foldWidth (subRows k) (subCols k)
def responseBits (hk : 0 < k) (i : ℕ) (z : Raw k) :=
  packedRows (responsesAt (blocksOf hk) i z)

def passed (hk : 0 < k) (i : ℕ) (z : Raw k) : Prop :=
  ∃ y, run (mergeRows k i)
    (ket (join (responseBits hk i z) (zeros (1+foldRoom (subRows k) (subCols k))))) = ket y ∧
      y (wire (area (subRows k) (subCols k)) (foldRoom (subRows k) (subCols k))) = true

theorem passed_iff (hk : 0 < k) (i : ℕ) (z : Raw k) :
    passed hk i z ↔ responseFlag (blocksOf hk) i z = true := by
  obtain ⟨y,hy,ey⟩ := foldCheck_sets (ruleBit i) (subRows k) (subCols k) (responseBits hk i z)
  constructor
  · rintro ⟨v,hv,h⟩
    have he : ket v = ket y := hv.symm.trans hy
    have eq : v = y := by
      by_contra hn
      have hh := congrArg (fun x => x v) he
      simp [NandCompiler.ket,hn,Ne.symm hn] at hh
    subst v
    exact ey.symm.trans h
  · exact fun h => ⟨y,hy,ey.trans h⟩

theorem path_decision (hk : 0 < k) (z : Raw k) :
    (∀ i : Fin (7*blocks k), passed hk i.val z) ↔
      ∃ L : FourierLabel k, BitCircuit.code (SmallValid.label L) = BitCircuit.code z := by
  have h := response_valid (blocksOf hk) (blocks_covering hk) z
  rw [← h]
  constructor
  · intro he i
    exact (passed_iff hk _ z).mp (he ⟨i.val,by rw [← subCols_eq]; exact i.isLt⟩)
  · intro he i
    exact (passed_iff hk i.val z).mpr (he ⟨i.val,by rw [subCols_eq]; exact i.isLt⟩)

theorem merge_cost (k i : ℕ) :
    (mergeRows k i).length ≤ 38*(k + blocks k) ∧ mergeWidth k ≤ 12*(k + blocks k) := by
  have he : area (subRows k) (subCols k) ≤ k+blocks k := by
    rw [area,subRows_eq,subCols_eq,Nat.mul_comm]
    exact SmallValid.total k
  refine ⟨(foldCheck_cost _ _ _).trans (Nat.mul_le_mul_left _ he),?_⟩
  have ht : subRows k + 1 ≤ area (subRows k) (subCols k) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hu : subCols k + 1 ≤ area (subRows k) (subCols k) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  unfold mergeWidth foldWidth foldRoom
  omega

theorem uniform_mergeRows : Uniform parameters (fun z => mergeWidth z.unpair.1)
    (fun z => mergeRows z.unpair.1 z.unpair.2) :=
  uniform_foldCheck (ruleBit_fast.comp TMPair.unpair.snd) (subRows_fast.comp TMPair.unpair.fst)
    (subCols_fast.comp TMPair.unpair.fst)

theorem uniform_mergeRows_inverse : Uniform parameters (fun z => mergeWidth z.unpair.1)
    (fun z => dagger (mergeRows z.unpair.1 z.unpair.2)) :=
  TMAdjoint.uniform_dagger uniform_mergeRows

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Digital Cost
section

/-! # Gate counts of the full grid transform, including the dense regime -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.PulseGrid
open Model PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open scoped Classical
variable {g r κ n : ℕ}

open HaarFinalParam
variable {K p c L : ℕ} {a A : ℝ}

theorem sequence_length (κ : ℕ) (ms : List (Axis g r)) :
    (gridSequence κ ms).length ≤ ms.length * (κ^2+3*κ+2) := by
  induction ms with
  | nil => simp [gridSequence]
  | cons m ms ih =>
    rw [gridSequence,append_cost,axisCircuit,Control.place_length,List.length_cons,add_mul,one_mul]
    exact Nat.add_le_add ih (centered_length κ)

theorem switch_length (κ n : ℕ) (ms : List (Axis g r)) (q q' : Bool) :
    (switchCircuit κ n ms q q').length ≤ ms.length * (κ^2+3*κ+2) := by
  have h : (forwardCircuit κ n ms).length ≤ ms.length * (κ^2+3*κ+2) := by
    rw [forwardCircuit,Control.place_length]
    exact sequence_length κ ms
  unfold switchCircuit
  split_ifs
  · exact Nat.zero_le _
  · exact h
  · exact (dagger_cost _).trans_le h

theorem full_length (g r κ n : ℕ) (q q' : Bool) :
    (switchCircuit κ n (univ : Finset (Axis g r)).toList q q').length ≤
      4*(g*r)*r * (κ^2+3*κ+2) := by
  simpa only [length_toList,card_univ,axes] using
    switch_length κ n (univ : Finset (Axis g r)).toList q q'

theorem dense_length (hg : g = Moments.groupCount K p) (hr : r = Moments.groupSize K p)
    (hd : 2^p ≤ K) (κ n : ℕ) (q q' : Bool) :
    (switchCircuit κ n (univ : Finset (Axis g r)).toList q q').length ≤
      8*K * (κ^2+3*κ+2) := by
  refine (full_length g r κ n q q').trans (Nat.mul_le_mul_right _ ?_)
  rw [hg,hr,Moments.group_partition,mul_assoc]
  have h := Moments.dense_capacity hd
  omega

def clockFactor (a A : ℝ) (c : ℕ) : ℝ :=
  (A+1+2+4*(a+(degree c:ℝ)+2)+2)/Real.log 2 + 4

theorem clock_upper (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hA : 0 < A) :
    ((clockDepth a A L c + 3 : ℕ):ℝ) ≤ clockFactor a A c * L := by
  have h₁ : 1 ≤ (L:ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hd : 0 < a + (degree c:ℝ) + 2 := by
    linarith [Nat.cast_nonneg (α:=ℝ) (power c),Nat.cast_nonneg (α:=ℝ) (degree c)]
  exact DigitalPulse.precision_upper (show 0 < A+1+2 by linarith) hd h₁

theorem dense_price (hg : g = Moments.groupCount K p) (hr : r = Moments.groupSize K p)
    (hd : 2^p ≤ K) (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hA : 0 < A)
    (n : ℕ) (q q' : Bool) :
    ((switchCircuit (2*clockDepth a A L c) n (univ : Finset (Axis g r)).toList q q').length:ℝ) ≤
      32 * K * (clockFactor a A c)^2 * (L:ℝ)^2 := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (dense_length hg hr hd (2*clockDepth a A L c) n q q')
  have hu := pow_le_pow_left₀ (by positivity) (clock_upper hL ha hA) 2
  push_cast at h hu
  refine h.trans ?_
  rw [show (32:ℝ) * K * clockFactor a A c ^ 2 * (L:ℝ)^2 =
    8*K * (4*(clockFactor a A c*L)^2) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [Nat.cast_nonneg (α:=ℝ) (clockDepth a A L c)]

end FourierSchur.PulseGrid

end
end

-- Pulse Grid Digital Data
section

/-! # Joint data words in the standard binary encoding, with no product-state restriction -/
set_option autoImplicit false
set_option maxHeartbeats 310000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.PulseGrid
open Model PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open scoped Classical
variable {g r κ n : ℕ}
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l : ℕ}

abbrev pairBits (k l g r : ℕ) :=
  width (Word k (2*(g*r)) × Word l (2*(g*r)))

theorem pair_width (k l g r : ℕ) :
    pairBits k l g r = (k+l) * Nat.clog 2 (2*(g*r)) := by
  change Fintype.card (Fin k) * Nat.clog 2 (2*(g*r)) +
    Fintype.card (Fin l) * Nat.clog 2 (2*(g*r)) = _
  rw [Fintype.card_fin,Fintype.card_fin,add_mul]

def wordRegister (I : Type) [Fintype I] [Encoding I] :
    EuclideanSpace ℂ I →ₗᵢ[ℂ] Space (width I) where
  toFun v := ∑ i, v i • NandCompiler.ket (code i)
  map_add' v w := by simp only [PiLp.add_apply,add_smul,sum_add_distrib]
  map_smul' c v := by simp only [PiLp.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,smul_sum]
  norm_map' v := by
    exact ShuffleLift.norm_basis (code (A:=I)) (fun _ _ h => Encoding.inj h) (fun i => v i)

def jointData (k l g r : ℕ) : States k l g r →ₗᵢ[ℂ] Space (pairBits k l g r) :=
  (wordRegister (Word k (2*(g*r)) × Word l (2*(g*r)))).comp
    (HaarPair.space k l (2*(g*r)) (g*r)).subtypeₗᵢ

def digitalWires (κ k l g r : ℕ) :=
  onGrid (V:=States k l g r) (n:=pairBits k l g r) g r κ (jointData k l g r)

def initialGrid (κ k l g r : ℕ) (q : Bool) (v : W k l g r) :=
  digitalWires κ k l g r (encodeBasis (2^κ) k l g r q v)

def unpackWire {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (J : E →ₗᵢ[ℂ] F) :=
  ContinuousLinearMap.adjoint J.toContinuousLinearMap

theorem unpackWire_apply {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (J : E →ₗᵢ[ℂ] F) (x : E) :
    unpackWire J (J x) = x :=
  DFunLike.congr_fun J.adjoint_comp_self x

def reconstruct (κ k l g r : ℕ) (w : Space (gridBits g r κ + pairBits k l g r)) :=
  ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=Field (Axis g r) (States k l g r))
    (F:=Digital (2^κ) k l g r) (boxE (Axis g r) (2^κ) (States k l g r))
    (unpackWire (E:=Digital (2^κ) k l g r) (F:=Space (gridBits g r κ + pairBits k l g r))
      (digitalWires κ k l g r) w)

theorem run_wires (hκ : 0 < κ) (ms : List (Axis g r)) (q q' : Bool) (x : Digital (2^κ) k l g r) :
    Model.run (switchCircuit κ (pairBits k l g r) ms q q') (digitalWires κ k l g r x) =
      digitalWires κ k l g r (switch (gridDFTList (2^κ) (States k l g r) ms) q q' x) := by
  have h := switch_exact (g:=g) (r:=r) (κ:=κ) (V:=States k l g r) (n:=pairBits k l g r) hκ ms (jointData k l g r) q q' x
  exact h

theorem circuit_defect (hκ : 0 < κ) (ms : List (Axis g r)) (q q' : Bool) (v : W k l g r) :
    ‖Model.run (switchCircuit κ (pairBits k l g r) ms q q') (initialGrid κ k l g r q v) -
        initialGrid κ k l g r q' v‖ =
      ‖changeDefect (k:=k) (l:=l) (2^κ) ms q q' v‖ := by
  rw [initialGrid,initialGrid,run_wires hκ,← map_sub,LinearIsometry.norm_map]
  unfold changeDefect coordDiff
  rw [direct_eq _ q q' (fun b => encodeBasis (2^κ) k l g r b v)]

theorem circuit_decoded (hκ : 0 < κ) (ms : List (Axis g r)) (q q' : Bool) (v : W k l g r) :
    reconstruct κ k l g r (Model.run (switchCircuit κ (pairBits k l g r) ms q q')
      (initialGrid κ k l g r q v)) - basisMap k l g r q' v =
      inverseDefect (k:=k) (l:=l) (2^κ) ms q q' v := by
  rw [initialGrid,run_wires hκ,reconstruct,unpackWire_apply]
  rfl

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Basis Fast
section

/-! # Polynomial-time emission of all coherent basis blocks -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot
open Model Model.Generation SmallEraseTM A2TM EffectiveLibraryBits EffectiveLibraryBinary
open RationalPair (library)
variable {α : Type} [Data α] {k l b n s i j v p : α → ℕ} {d : α → Bool} {F : Writer}

theorem choices_small (hb : Small b) : Small (fun a => library.choices (b a)) :=
  (hb.sub (Small.const 1)).mul (Small.const (library.count+1))

theorem ports_fast (hb : Fast b) (hs : Fast s) (hi : Fast i) (hj : Fast j) (hv : Fast v)
    (t : Fin 3) : Fast (fun a => ports ((b a+1)*i a) (v a/64)
      (s a + (v a + library.choices (b a)*j a)) t) := by
  unfold ports
  by_cases ht : t.val = 2
  · simp only [if_pos ht]
    have hq : Fast (fun a => library.choices (b a)) :=
      nat_mul.comp ((nat_sub.comp (hb.pair (fast_const 1))).pair (fast_const (library.count+1)))
    exact nat_add.comp (hs.pair (nat_add.comp (hv.pair (nat_mul.comp (hq.pair hj)))))
  · simp only [if_neg ht]
    have ha := nat_mul.comp ((nat_add.comp (hb.pair (fast_const 1))).pair hi)
    have he := TMDiv.nat_div.comp (hv.pair (fast_const 64))
    exact nat_add.comp ((nat_add.comp (he.pair (fast_const t.val))).pair ha)

theorem piece_fast (hf : Sound F) (hd : Fast d) (hb : Fast b) (hs : Fast s)
    (hi : Fast i) (hj : Fast j) (hv : Fast v) (hp : Small p) :
    Fast (fun a => pieceTape F (d a) (b a) (s a) (i a) (j a) (v a) (p a)) := by
  have hc : Fast (fun a => (WalkPrinter.choice (v a)).val) :=
    TMDiv.nat_mod.comp (hv.pair (fast_const (library.count+1)))
  let w := fun a => ports ((b a+1)*i a) (v a/64) (s a + (v a + library.choices (b a)*j a))
  have ha (c : Bool) : Fast (fun a => F c (WalkPrinter.choice (v a)) (w a) (p a)) :=
    WalkPrinter.dispatch hc (fun t a => F c t (w a) (p a))
      (fun t => (hf c t).1 (w:=w) (ports_fast hb hs hi hj hv) hp)
  have he (a : α) : pieceTape F (d a) (b a) (s a) (i a) (j a) (v a) (p a) =
      if d a then F true (WalkPrinter.choice (v a)) (w a) (p a)
      else F false (WalkPrinter.choice (v a)) (w a) (p a) := by
    cases d a <;> rfl
  simp only [he]
  exact hd.branch (ha true) (ha false)

theorem rowProgram_fast (hf : Sound F) (hd : Fast d) (hb : Small b)
    (hs : Fast s) (hi : Fast i) (hj : Fast j) (hp : Small p) :
    Fast (fun a => rowProgram F (d a) (b a) (s a) (i a) (j a) (p a)) := by
  apply fast_range (choices_small hb)
    (fun a v => pieceTape F (d a) (b a) (s a) (i a) (j a) v (p a))
  have h := fast_id (α:=α × Ix)
  exact piece_fast hf (hd.comp h.fst) (hb.binary.comp h.fst) (hs.comp h.fst) (hi.comp h.fst)
    (hj.comp h.fst) (Small.of_fast h.snd).binary (hp.comp h.fst)

theorem site_fast (hf : Sound F) (hd : Fast d) (hb : Small b) (hn : Small n)
    (hs : Fast s) (hi : Fast i) (hp : Small p) :
    Fast (fun a => siteTape F (d a) (b a) (n a) (s a) (i a) (p a)) := by
  apply fast_range hn (fun a j => rowProgram F (d a) (b a) (s a) (i a) (n a-1-j) (p a))
  have h := fast_id (α:=α × Ix)
  have hj := ((hn.comp h.fst).sub (Small.const 1)).sub (Small.of_fast h.snd)
  exact rowProgram_fast hf (hd.comp h.fst) (hb.comp h.fst) (hs.comp h.fst) (hi.comp h.fst)
    hj.binary (hp.comp h.fst)

theorem basis_fast (hf : Sound F) (hk : Small k) (hl : Small l) (hb : Small b)
    (hn : Small n) (hd : Fast d) (hp : Small p) :
    Fast (fun a => basisTape F (k a) (l a) (b a) (n a) (d a) (p a)) := by
  apply fast_range (hk.add hl) (fun a i => siteTape F (side (k a) i (d a))
    (b a) (n a) (dataSize (k a) (l a) (b a)) i (p a))
  have h := fast_id (α:=α × Ix)
  have hi := Small.of_fast h.snd
  have he := (hk.add hl).mul (hb.add (Small.const 1))
  have hd' : Fast (fun x : α × Ix => side (k x.1) x.2.val (d x.1)) :=
    A2TM.choose (hi.lt (hk.comp h.fst)) (fast_const false) (hd.comp h.fst)
  exact site_fast hf hd' (hb.comp h.fst) (hn.comp h.fst) (he.binary.comp h.fst) hi.binary
    (hp.comp h.fst)

end FourierSchur.OriginalAlphabet.Hot

end
end

-- Small Uniform Response Record
section

/-! # The rectangular response table is written with its two indices in the order of the fold -/
set_option autoImplicit false
set_option maxHeartbeats 230000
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

open BitCircuit (width loc Encoding)
open NandCompiler (Apart ZeroOn)
abbrev ReplyTable (m n : ℕ) := Fin (n+1) → Fin (m+1) → Bool

def replyIndex (m n : ℕ) (i : Fin (area m n)) : Fin (width (ReplyTable m n)) :=
  let p : Fin (m+1) × Fin (n+1) := finProdFinEquiv.symm i
  loc (Fin (n+1)) _ (p.2,loc (Fin (m+1)) _ (p.1,0))

theorem replyIndex_bijective (m n : ℕ) : Function.Bijective (replyIndex m n) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,?_⟩
  · intro i j e
    have h := Prod.mk.inj ((loc (Fin (n+1)) _).injective e)
    have h' := Prod.mk.inj ((loc (Fin (m+1)) _).injective h.2)
    exact finProdFinEquiv.symm.injective (Prod.ext h'.1 h.1)
  · simp only [Fintype.card_fin,ReplyTable,BitCircuit.width_function]
    change (m+1)*(n+1) = (n+1)*((m+1)*1)
    ring

def replyEquiv (m n : ℕ) := Equiv.ofBijective _ (replyIndex_bijective m n)

theorem reply_index_code (x : ReplyTable m n) (j : Fin (area m n)) :
    BitCircuit.code x (replyEquiv m n j) = packedRows x j := by
  let p : Fin (m+1) × Fin (n+1) := finProdFinEquiv.symm j
  exact (BitCircuit.code_loc x p.2 (loc (Fin (m+1)) _ (p.1,0))).trans
    (BitCircuit.code_loc (x p.2) p.1 0)

def putAt {s z W : ℕ} (h : s+z ≤ W) (i : Fin z) : Fin W := ⟨s+i.val,by omega⟩

theorem put_inj {s z W : ℕ} (h : s+z ≤ W) : Function.Injective (putAt h) := by
  intro i j he
  have hh : s+i.val = s+j.val := congrArg Fin.val he
  exact Fin.ext (Nat.add_left_cancel hh)

variable {A : Type} [Encoding A] {H D G : ℕ}

def Records (F : A → ReplyTable m n)
    (U : Circuit (width A+(1+H))) : Prop :=
  ∀ z, ∃ v, run U (ket (join (BitCircuit.code z) (zeros (1+H)))) = ket v ∧
    v (wire (width A) H) = false ∧
    (∀ i : Fin (area m n), ∀ j, j.val = width A+1+i.val → v j = packedRows (F z) i) ∧
    ∀ j, width A+1+area m n ≤ j.val → v j = false

theorem record_exists {F : A → ReplyTable m n} (h : SmallBatch.Realizes F D G)
    (hh : area m n+D ≤ H) :
    ∃ U : Circuit (width A+(1+H)), U.length ≤ G ∧ Records F U := by
  have ho : width A+1+area m n ≤ width A+(1+H) := by omega
  have hw : width A+1+area m n+D ≤ width A+(1+H) := by omega
  let o := putAt ho ∘ (replyEquiv m n).symm
  let a := left (width A) (1+H)
  let t := putAt hw
  have ha (i : Fin (width A)) : (a i).val = i.val := rfl
  have hu (i) : (o i).val = width A+1+((replyEquiv m n).symm i).val := rfl
  have ht (i : Fin D) : (t i).val = width A+1+area m n+i.val := rfl
  have h₁ : Apart a o := by
    intro i j e
    have e' := congrArg Fin.val e
    rw [ha,hu] at e'; omega
  have h₂ : Apart a t := by
    intro i j e
    have e' := congrArg Fin.val e
    rw [ha,ht] at e'; omega
  have h₃ : Apart o t := by
    intro i j e
    have e' := congrArg Fin.val e
    rw [hu,ht] at e'; omega
  obtain ⟨c,hc,ec⟩ := h a o t ((put_inj ho).comp (replyEquiv m n).symm.injective)
    (put_inj hw) h₁ h₂ h₃
  refine ⟨c,hc,fun z => ?_⟩
  let x := join (BitCircuit.code z) (zeros (1+H))
  have hz : ZeroOn t x := fun i => bank_zero (N:=width A) _ _ (by rw [ht];omega)
  obtain ⟨v,hv,ev,fv⟩ := ec z x (funext fun i => join_left _ _ i) hz
  refine ⟨v,hv,?_,?_,?_⟩
  · have he : ∀ i, o i ≠ wire (width A) H := by
      intro i e
      have e' := congrArg Fin.val e
      rw [hu,SmallReflectionTM.wire_val] at e';omega
    exact (fv _ he).trans (join_right _ _ _)
  · intro i j hj
    have hj' : j = o (replyEquiv m n i) := by
      apply Fin.ext
      rw [hu,Equiv.symm_apply_apply,hj]
    rw [hj',ev,reply_index_code,show x (o (replyEquiv m n i)) = false from
      bank_zero (N:=width A) _ _ (by rw [hu];omega),Bool.false_xor]
  · intro j hj
    have he : ∀ i, o i ≠ j := by
      intro i e
      have e' := congrArg Fin.val e
      rw [hu] at e';omega
    exact (fv _ he).trans (bank_zero (N:=width A) _ _ (by omega))

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Integral
section

/-! # The exact cell averages of vacuum in the physical oscillator coordinates -/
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

open MeasureTheory Grid
theorem gaussian_same (x : ℝ) :
    (HermiteState.gaussian x : ℂ) = GridGaussian.gaussian x := by
  have h : Real.pi ^ (-(1:ℝ)/4) = (√(√Real.pi))⁻¹ := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul Real.pi_pos.le,
      ← Real.rpow_neg Real.pi_pos.le]
    congr 1
    norm_num
  rw [HermiteState.gaussian,h,Complex.ofReal_mul,Complex.ofReal_inv,
    GridGaussian.gaussian,GridGaussian.envelope]
  simp only [div_eq_mul_inv,mul_comm]

def cellAmplitude (N : ℕ) [NeZero N] (j : ZMod N) : ℂ :=
  Grid.encode (spacing N) GridGaussian.gaussian (signed j)

theorem product_average {M V : Type} [Fintype M] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {N : ℕ} [NeZero N]
    (z : M → ZMod N) (v : V) :
    PulseGrid.average (fun x : M → ℝ => (∏ i, GridGaussian.gaussian (x i)) • v) z =
      (∏ i, cellAmplitude N (z i)) • v := by
  rw [PulseGrid.average,integral_smul_const,cube,volume_pi,Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun _ : M => GridGaussian.gaussian)]
  simp only [cellAmplitude,Grid.encode,Complex.real_smul,prod_mul_distrib,
    prod_const,card_univ]
  rw [← Complex.ofReal_pow,← smul_assoc,Complex.real_smul]

theorem projection {N : ℕ} [NeZero N] (q : Bool) (v : States k l g r)
    (z : Axis g r → ZMod N) :
    encodeBasis N k l g r q ((family k l g r).incl (initial g r v)) z =
      (∏ i, cellAmplitude N (z i)) • v := by
  rw [encodeBasis,LinearMap.comp_apply,LinearIsometry.coe_toLinearMap,
    basisMap,seen_incl]
  change boxE (Axis g r) N (States k l g r) (waves q (initial g r v)) z = _
  rw [boxE_apply N _ (waves_ae q (initial g r v))]
  have he (u : Point g r) : read q u (initial g r v) =
      (∏ i, GridGaussian.gaussian (u i)) • v := by
    rw [initial,read_tmul]
    change eval q u (Fock.basis ((),0)) • v = _
    simp only [eval_vacuum,gaussian_same]
  simp_rw [he]
  exact product_average _ _

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Pulse Grid Digital Schedule
section

/-! # Actual design seeds and reference systems at the precision of the physical circuit -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.PulseGrid
open Model PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open scoped Classical
variable {g r κ n : ℕ}
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l : ℕ}

set_option maxHeartbeats 1200000
open HaarFinalParam
variable {K D L c h : ℕ} {a A : ℝ}

theorem physical_grid {I : Type*}
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ duration L c)
    (q q' : Bool) (hA : 0 < A) :
    let κ := clockDepth a A L c
    let b := 2*κ
    let op := chosen r (chosen_count hg) dual
    let v := fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t h
    let ms := (univ : Finset (Axis g r)).toList
    let U := switchCircuit b (pairBits k l g r) ms q q'
    let w := fun i z => Model.run U (initialGrid b k l g r q (v i z))
    let e := fun i => ∑ z, ‖w i z - initialGrid b k l g r q' (v i z)‖^2
    let f := fun i => ∑ z, ‖reconstruct b k l g r (w i z) - basisMap k l g r q' (v i z)‖^2
    (Summable e ∧ √(∑' i, e i) ≤ Real.exp (-(A*L))) ∧
      (Summable f ∧ √(∑' i, f i) ≤ 2 * Real.exp (-(A*L))) := by
  have hb : 0 < 2*clockDepth a A L c := by
    have := (clock_bounds hL ha hA).1
    omega
  simp only [circuit_defect hb,circuit_decoded hb]
  exact common_precision (k:=k) (l:=l) (h:=h) hg hr dual dist x p t hL ha hD hh hk hk' hx ht q q' hA

theorem wordRegister_at {I : Type} [Fintype I] [Encoding I] (x : EuclideanSpace ℂ I) (i : I) :
    wordRegister I x (code i) = x i := by
  change (∑ j, x j • NandCompiler.ket (code j)) (code i) = _
  rw [BinaryQFT.sum_at]
  have hi : Function.Injective (code (A:=I)) := fun _ _ h => Encoding.inj h
  simp [NandCompiler.ket,hi.eq_iff]

theorem wires_at (x : Digital (2^κ) k l g r) (z : Axis g r → ZMod (2^κ))
    (i : Word k (2*(g*r)) × Word l (2*(g*r))) :
    digitalWires κ k l g r x
        (Control.pack (Control.flat (gridBits g r κ) (pairBits k l g r)) (code i) (gridCode z)) =
      (x z).val i := by
  change allCells (fun j => jointData k l g r (x j)) _ = _
  rw [cells_at]
  exact wordRegister_at (x z).val i

theorem padded_clock (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hA : 0 < A)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) :
    bits L c D ≤ clockDepth a A L c := by
  have h₁ : 1 ≤ (L:ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have h₂ : 2 ≤ a+(degree c:ℝ)+2 := by
    linarith [Nat.cast_nonneg (α:=ℝ) (degree c), Nat.cast_nonneg (α:=ℝ) (power c)]
  have he := (DigitalPulse.Arithmetic.bits_control (show 0 < A+1 by linarith) h₂ h₁).2.1
  have hp : ((2^bits L c D:ℕ):ℝ) ≤ (2:ℝ)^clockDepth a A L c := by
    refine (padded_size hL ha hD).2.2.trans (le_trans (Real.exp_le_exp.mpr ?_) he)
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) (degree c)]) (by positivity)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact_mod_cast hp

theorem dense_wires (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hd : 2^bits L c D ≤ K)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hA : 0 < A) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hk : k ≤ K) (hl : l ≤ K) :
    ((gridBits g r (2*clockDepth a A L c) + pairBits k l g r : ℕ):ℝ) ≤
      18 * K * clockFactor a A c * L := by
  let b := clockDepth a A L c
  have hs : g*r = 2^bits L c D := by rw [hg,hr,Moments.group_partition]
  have hr' : g*r*r ≤ 2*K := by rw [hs,hr]; exact Moments.dense_capacity hd
  have hc := padded_clock hL ha hA hD
  have hw : gridBits g r (2*b) + pairBits k l g r ≤ 18*K*(b+3) := by
    rw [grid_width,pair_width,hs,← pow_succ',Nat.clog_pow _ _ (by decide)]
    rw [show 4*g*r*r*(2*b) = 8*(g*r*r)*b by ring]
    refine (Nat.add_le_add (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 8 hr'))
      (Nat.mul_le_mul (Nat.add_le_add hk hl) (Nat.add_le_add_right hc 1))).trans ?_
    change _ ≤ 18*K*(b+3)
    change 8*(2*K)*b + (K+K)*(b+1) ≤ _
    nlinarith
  refine (Nat.cast_le (α:=ℝ) |>.mpr hw).trans ?_
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat (n:=18),mul_assoc ((18:ℝ)*K)]
  exact mul_le_mul_of_nonneg_left (clock_upper hL ha hA) (by positivity)

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Basis Request
section

/-! # Binary input parameters for the basis program

All four sizes are binary and the orientation is one bit. In the empty
cases the machine only prints the binary width. No unary register is
expanded at the expense of an empty circuit.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot.Basis
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryBinary
open EffectiveLibraryTime A2TM
open RationalPair (library)
open TMPlaceCore (fast_unsigned)
open Polynomial (X eval_X)

abbrev Input := ℕ × ℕ × ℕ × ℕ × Bool

def toNum (x : Input) :=
  Nat.pair (Nat.pair x.1 x.2.1) (Nat.pair (Nat.pair x.2.2.1 x.2.2.2.1) x.2.2.2.2.toNat)

def ofNum (z : ℕ) : Input :=
  (z.unpair.1.unpair.1,z.unpair.1.unpair.2,z.unpair.2.unpair.1.unpair.1,
    z.unpair.2.unpair.1.unpair.2,decide (z.unpair.2.unpair.2 = 1))

theorem of_to (x : Input) : ofNum (toNum x) = x := by
  rcases x with ⟨k,l,b,n,_|_⟩ <;> simp [ofNum,toNum]

def parameters : Encoding Input Bool where
  encode x := encodeNat (toNum x)
  decode s := some (ofNum (decodeNat s))
  decode_encode x := by simp [of_to]

def size (x : Input) := total x.1 x.2.1 x.2.2.1 x.2.2.2.1
def program (x : Input) : Circuit (size x) := change x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
def count (x : Input) := (x.1+x.2.1)*(x.2.2.2.1*(library.choices x.2.2.1*9))
def cap (r : ℕ) (x : Input) := if count x = 0 then 0 else r

theorem program_count (x : Input) : (program x).length = count x := change_length _ _ _ _ _

theorem fast_ofNum : Fast ofNum := by
  have h := TMPair.unpair
  have ha := TMPair.unpair.comp h.fst
  have hb := TMPair.unpair.comp h.snd
  have hc := TMPair.unpair.comp hb.fst
  exact ha.fst.pair (ha.snd.pair (hc.fst.pair (hc.snd.pair
    (nat_eq.comp (hb.snd.pair (fast_const 1))))))

theorem fast_choices : Fast (fun x : Input => library.choices x.2.2.1) :=
  nat_mul.comp ((nat_sub.comp ((fast_id (α:=Input)).snd.snd.fst.pair
    (fast_const 1))).pair (fast_const (library.count+1)))

theorem fast_size : Fast size := by
  have h := fast_id (α:=Input)
  have hd := nat_mul.comp ((nat_add.comp (h.fst.pair h.snd.fst)).pair
    (nat_add.comp (h.snd.snd.fst.pair (fast_const 1))))
  exact nat_add.comp (hd.pair (nat_mul.comp (h.snd.snd.snd.fst.pair fast_choices)))

theorem fast_count : Fast count := by
  have h := fast_id (α:=Input)
  exact nat_mul.comp ((nat_add.comp (h.fst.pair h.snd.fst)).pair
    (nat_mul.comp (h.snd.snd.snd.fst.pair (nat_mul.comp (fast_choices.pair (fast_const 9))))))

theorem fast_cap {r : Input → ℕ} (hr : Fast r) : Fast (fun x => cap (r x) x) :=
  A2TM.choose (nat_eq.comp (fast_count.pair (fast_const 0))) (fast_const 0) hr

theorem cap_bound (x : Input) :
    cap x.1 x ≤ count x ∧ cap x.2.1 x ≤ count x ∧ cap x.2.2.1 x ≤ count x ∧
    cap x.2.2.2.1 x ≤ count x := by
  rcases x with ⟨k,l,b,n,d⟩
  by_cases h : count (k,l,b,n,d) = 0
  · simp [cap,h]
  simp only [cap,if_neg h]
  simp only [count]
  change (k+l)*(n*(library.choices b*9)) ≠ 0 at h
  have ha := left_ne_zero_of_mul h
  have hb := right_ne_zero_of_mul h
  have hn := left_ne_zero_of_mul hb
  have hu := right_ne_zero_of_mul hb
  have hq := left_ne_zero_of_mul hu
  have h₁ := Nat.le_mul_of_pos_right (k+l) (Nat.pos_of_ne_zero hb)
  have h₂ := Nat.le_mul_of_pos_left (n*(library.choices b*9)) (Nat.pos_of_ne_zero ha)
  have h₃ := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hu)
  have h₄ := Nat.le_mul_of_pos_left (library.choices b*9) (Nat.pos_of_ne_zero hn)
  have h₅ : b ≤ library.choices b*9 := by
    change (b-1)*64 ≠ 0 at hq
    change b ≤ (b-1)*64*9
    omega
  omega

abbrev Cost := charge parameters program
abbrev Query := query parameters

theorem query_eq (t : Input × ℕ) : Query t = unsigned (toNum t.1) ++ unsigned t.2 := by
  simp only [Query,query,parameters,EffectiveLibraryOutput.request,unsigned,List.append_assoc]

theorem read_input : Writes Cost Query (fun t => code t.1) := by
  have hk : Writes Cost Query (fun t => code (toNum t.1)) := by
    have h := Poly.apply (show Poly (fun s => code (TMParse.number s)) from TMParse.number_fast)
      (query_bound parameters program)
    change Writes Cost Query (fun t => code (TMParse.number (Query t))) at h
    simp only [query_eq,TMParse.number_unsigned] at h
    exact h
  have h := fast_ofNum.apply (u:=fun t : Input × ℕ => toNum t.1) hk
  simpa only [of_to] using h

theorem read_field {r : Input → ℕ} (hr : Fast r) (h : ∀ x, cap (r x) x ≤ count x) :
    Writes Cost Query (fun t => code (Ix.mk (cap (r t.1) t.1))) := by
  have h₁ := (fast_unsigned.comp (fast_cap hr)).apply (u:=fun t : Input × ℕ => t.1) read_input
  apply EffectiveLibraryArithmetic.decode (n:=fun t : Input × ℕ => cap (r t.1) t.1) h₁ X
  intro t
  rw [eval_X,Cost,charge,program_count]
  exact (h t.1).trans (by omega)

theorem read_p : Writes Cost Query (fun t => code (Ix.mk t.2)) := by
  have hp : Writes Cost Query (fun t => unsigned t.2) := by
    have h := Poly.apply (show Poly TMParse.rest from TMParse.rest_fast) (query_bound parameters program)
    change Writes Cost Query (fun t => TMParse.rest (Query t)) at h
    simpa only [query_eq,TMParse.rest_unsigned] using h
  exact EffectiveLibraryArithmetic.decode (n:=fun t : Input × ℕ => t.2) hp X
    (fun t => by rw [eval_X,Cost,charge]; omega)

end FourierSchur.OriginalAlphabet.Hot.Basis

end
end

-- Small Uniform Head Test
section

/-! # Feed the tested response block into the reserved first flag, then undo the test -/
set_option autoImplicit false
set_option maxHeartbeats 160000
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

variable {H : ℕ}

def headLayout (h : n+3+(1+a) ≤ H) (N : ℕ) :=
  probeLayout (s:=N+1) (n:=n) (a:=a) (W:=N+(1+H)) le_rfl
    (show N+1+n+3+(1+a) ≤ N+(1+H) by omega)

theorem head_fresh (h : n+3+(1+a) ≤ H) (N : ℕ) (j : Fin (n+(1+a))) :
    headLayout h N (.inl j) ≠ wire N H := by
  intro e
  have he : (headLayout h N (.inl j)).val = N := congrArg Fin.val e
  rw [headLayout,probe_val,probeAddress] at he
  dsimp only at he
  split at he <;> omega

def headTest (h : n+3+(1+a) ≤ H) (N : ℕ) (T : Circuit (n+(1+a))) :=
  copyBack (place (headLayout h N) T) _ (wire N H) (head_fresh h N (wire n a))

theorem head_length (h : n+3+(1+a) ≤ H) (N : ℕ) (T : Circuit (n+(1+a))) :
    (headTest h N T).length = 2*T.length+1 := by
  rw [headTest,copyBack_length,place_length]

theorem head_run (h : n+3+(1+a) ≤ H) {T : Circuit (n+(1+a))} {f : Bits n → Bool}
    (hT : Sets f T) {v : Bits (N+(1+H))} {x : Bits n}
    (hv : v (wire N H) = false)
    (hx : ∀ i : Fin n, ∀ j, j.val = N+1+i.val → v j = x i)
    (hz : ∀ j, N+1+n ≤ j.val → v j = false) :
    run (headTest h N T) (ket v) = ket (Function.update v (wire N H) (f x)) := by
  have he := copyBack_test hT (headLayout h N) _ (head_fresh h N) v x
    (fun j => hx j _ (probe_input _ _ j))
    (fun j => hz _ (by rw [headLayout,probe_work];omega))
  rw [hv,Bool.false_xor] at he
  exact he

theorem uniform_headTest {s w v u : ℕ → ℕ} {T : ∀ q, Circuit (v q+(1+u q))}
    (hs : Fast s) (hw : Fast w) (hv : Fast v)
    (h : ∀ q, v q+3+(1+u q) ≤ w q)
    (hT : Uniform parameters (fun q => v q+(1+u q)) T) :
    Uniform parameters (fun q => s q+(1+w q)) (fun q => headTest (h q) (s q) (T q)) := by
  have ha := succ_fast.comp hs
  have hn := nplus ha hv
  have hW := nplus hs (nplus (fast_const 1) hw)
  have hp := uniform_probed hT ha hv hn hW (fun _ => le_rfl)
    (fun q => show s q+1+v q+3+(1+u q) ≤ s q+(1+w q) by have := h q;omega)
  have ht : Fast (fun q => (headLayout (h q) (s q) (.inl (wire (v q) (u q)))).val) := by
    simp only [headLayout,probe_flag]
    exact nplus hn (fast_const 3)
  exact uniform_copyBack (j:=fun q => wire (s q) (w q)) hp hW ht hs
    (fun q => head_fresh (h q) (s q) (wire _ _))

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Vacuum
section

/-! # Vacuum at the actual digital grid interface and simultaneous signed preparation -/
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

open Grid GridGaussian GridOperators GaussianDeficit GridFourier
open ExactThree (ket zeroBits)
open GaussianPreparation (realCost gaussian_signed)

def oneLine (κ : ℕ) := BinaryQFT.encode κ (cellAmplitude (2^κ))

theorem oneLine_norm (κ : ℕ) : ‖oneLine κ‖ ≤ 1 := by
  let v := gaussian_lp.toLp gaussian
  have hv : ‖v‖ = 1 := by
    have h : ‖v‖^2 = 1 := by
      rw [← lp_energy, energy_ae gaussian_lp.coeFn_toLp]
      exact gaussian_norm_integral
    nlinarith [norm_nonneg v]
  have he : ‖oneLine κ‖ = ‖E (2^κ) ℂ v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.norm_sq_eq,
      PiLp.norm_sq_eq_of_L2]
    refine Fintype.sum_equiv (BinaryQFT.label κ) _ _ ?_
    intro b
    rw [E_representative _ v gaussian_lp.coeFn_toLp]
    rfl
  exact he.trans_le ((sample_bound _ v).trans_eq hv)

def bank (κ g r : ℕ) : Space (gridBits g r κ) :=
  GridTensor.tensor (fun _ : Axis g r => oneLine κ)

theorem bank_norm (κ g r : ℕ) : ‖bank κ g r‖ ≤ 1 := by
  rw [bank,GridTensor.tensor_norm]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => oneLine_norm κ)

theorem bank_at (z : Axis g r → ZMod (2^κ)) :
    bank κ g r (gridCode z) = ∏ i, cellAmplitude (2^κ) (z i) := by
  rw [bank,gridCode,GridTensor.tensor_code]
  simp only [oneLine,BinaryQFT.encode_at,CountCoordinates.binary,RingEquiv.apply_symm_apply]

theorem vacuum (κ : ℕ) (d : Bool) (v : States k l g r) :
    initialGrid κ k l g r d ((family k l g r).incl (initial g r v)) =
      withSeed (bank κ g r) (jointData k l g r v) := by
  change allCells (κ:=κ) (g:=g) (r:=r) (fun z => jointData k l g r
    (encodeBasis (2^κ) k l g r d ((family k l g r).incl (initial g r v)) z)) = _
  simp only [projection,map_smul,allCells,PulseCompact.join,TensorCall.controlled,one_smul,withSeed]
  refine Fintype.sum_equiv (Equiv.ofBijective _ ⟨grid_inj g r κ,grid_surj g r κ⟩) _ _ ?_
  intro z
  rw [← bank_at z]
  rfl

def prepPrice (p g r : ℕ) := Fintype.card (Axis g r) * (realCost p + 1)
def prepError (p g r : ℕ) : ℝ := Fintype.card (Axis g r) * (5 * spacing (2^(2*p)))

theorem prepare_bank (p g r : ℕ) (hp : 2 ≤ p) :
    ∃ c : Circuit (gridBits g r (2*p)), c.length ≤ prepPrice p g r ∧
      ‖run c (ket (zeroBits _)) - bank (2*p) g r‖ ≤ prepError p g r := by
  obtain ⟨c,hc,he⟩ := gaussian_signed p hp
  obtain ⟨d,hd,hd'⟩ := GridTensorCore.parallel (X:=Unit) (GridTensor.array (Axis g r) (2*p))
    (fun _ => c) (fun _ _ => ket (zeroBits (2*p))) (fun _ _ => oneLine (2*p))
    (fun _ => 5*spacing (2^(2*p))) (fun _ _ => (ExactThree.ket_norm _).le)
    (fun _ _ => oneLine_norm _) (fun _ _ => he)
  refine ⟨d,?_,?_⟩
  · rw [hd,sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_left _ hc
  · have h := hd' ()
    simp only [GridTensor.state_zero,sum_const,card_univ,nsmul_eq_mul] at h
    exact h

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Pulse Grid Basis Walsh
section

/-! # The physical Walsh matrix on binary group addresses -/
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

def bitProduct (x y : Bits b) (i : Fin b) : ℂ :=
  (-1:ℂ)^((x i).toNat * (y i).toNat) / Real.sqrt 2

def transformBits : List (Fin b) → Circuit b
  | [] => []
  | i :: is => transformBits is ++ [hGate i]

theorem partial_walsh (x y : Bits b) (is : List (Fin b)) (hd : is.Nodup) :
    run (transformBits is) (ket x) y =
      if ∀ i ∉ is.toFinset, y i = x i then ∏ i ∈ is.toFinset, bitProduct x y i else 0 := by
  induction is generalizing y with
  | nil =>
    change ket x y = _
    simp [ket,funext_iff]
  | cons i is ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hd
    have hn : i ∉ is.toFinset := by simpa
    have hs (z : Bits b) (hz : z i ≠ x i) : run (transformBits is) (ket x) z = 0 := by
      rw [ih z ht,if_neg (fun h => hz (h i hn))]
    rw [transformBits,run_append]
    change (hGate i).act (run (transformBits is) (ket x)) y = _
    rw [hadamard_sparse _ _ _ _ hs,ih _ ht,List.toFinset_cons,prod_insert hn]
    have hp : (∀ j ∉ is.toFinset, Function.update y i (x i) j = x j) ↔
        (∀ j ∉ insert i is.toFinset, y j = x j) := by
      constructor
      · intro h j hj
        simp only [mem_insert,not_or] at hj
        obtain ⟨h₁,h₂⟩ := hj
        simpa only [Function.update_of_ne h₁] using h j h₂
      · intro h j hj
        by_cases he : j = i
        · subst j; exact Function.update_self _ _ _
        rw [Function.update_of_ne he]
        exact h j (by simp [he,hj])
    have hu : ∏ j ∈ is.toFinset, bitProduct x (Function.update y i (x i)) j =
        ∏ j ∈ is.toFinset, bitProduct x y j := by
      apply prod_congr rfl
      intro j hj
      have hj' : j ≠ i := by rintro rfl; exact hn hj
      rw [bitProduct,bitProduct,Function.update_of_ne hj']
    rw [if_congr hp hu rfl]
    split
    · exact mul_comm _ _
    · rw [zero_mul]

def addressBits (hg : g = 2^b) : Fin g ≃ Bits b :=
  (finCongr hg).trans (MPSCoordinates.index b).symm

theorem address_number (hg : g = 2^b) (x : Fin g) :
    number (addressBits hg x) = x.val := by
  change (MPSCoordinates.index b (addressBits hg x)).val = _
  rw [addressBits,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem address_digit (hg : g = 2^b) (x : Fin g) (i : Fin b) :
    addressBits hg x i = x.val.testBit i.val := by
  rw [← GridFlagAux.number_bit (addressBits hg x) i, address_number]

theorem sqrt_count (b : ℕ) : Real.sqrt ((2:ℝ)^b) = (Real.sqrt 2)^b := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity),← pow_mul,mul_comm b,pow_mul,Real.sq_sqrt (by norm_num)]

theorem bitProduct_walsh (hg : g = 2^b) (x y : Fin g) :
    (∏ i : Fin b, bitProduct (addressBits hg x) (addressBits hg y) i) =
      FockCoupling.walsh y x := by
  have hs : ∑ i : Fin b, ((addressBits hg x i).toNat * (addressBits hg y i).toNat) =
      ∑ j ∈ range g, FockWalsh.bitExponent y x j := by
    calc
      _ = ∑ i : Fin b, FockWalsh.bitExponent y x i.val := by
        apply sum_congr rfl
        intro i _
        rw [address_digit,address_digit,FockWalsh.bitExponent]
        cases x.val.testBit i.val <;> cases y.val.testBit i.val <;> rfl
      _ = ∑ j ∈ range b, FockWalsh.bitExponent y x j := Fin.sum_univ_eq_sum_range _ _
      _ = _ := by
        refine sum_subset (range_mono (hg ▸ Nat.lt_two_pow_self.le)) ?_
        intro j _ hj
        have hj' := le_of_not_gt (mt mem_range.mpr hj)
        have hy : y.val < 2^j := y.isLt.trans_le (hg.trans_le (Nat.pow_le_pow_right (by decide) hj'))
        simp [FockWalsh.bitExponent,Nat.testBit_lt_two_pow hy]
  simp only [bitProduct,prod_div_distrib,prod_pow_eq_pow_sum,hs,prod_const,card_univ,
    Fintype.card_fin]
  have he : (Real.sqrt g:ℂ) = (Real.sqrt 2:ℂ)^b := by
    rw [hg,Nat.cast_pow,Nat.cast_ofNat,sqrt_count,Complex.ofReal_pow]
  rw [FockCoupling.walsh,he,div_eq_mul_inv]
  rfl

theorem walsh_entry (hg : g = 2^b) (x y : Fin g) :
    run (transformBits (List.finRange b)) (ket (addressBits hg x)) (addressBits hg y) =
      FockCoupling.walsh y x := by
  rw [partial_walsh _ _ _ (List.nodup_finRange b)]
  have he : (List.finRange b).toFinset = univ := by ext; simp
  rw [he,if_pos (by simp),bitProduct_walsh]

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Basis TM
section

/-! # Definition 2.1 for the full coherent word-pair basis circuit and its adjoint -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot.Basis
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open TMPlaceCore (fast_unsigned)
open EffectiveLibraryInteger (tuple)

abbrev Arg := Ix × Ix × Ix × Ix × Bool × Ix

def arg (t : Input × ℕ) : Arg :=
  (⟨cap t.1.1 t.1⟩,⟨cap t.1.2.1 t.1⟩,⟨cap t.1.2.2.1 t.1⟩,⟨cap t.1.2.2.2.1 t.1⟩,
    t.1.2.2.2.2,⟨t.2⟩)

theorem parse_arg : Writes Cost Query (fun t => code (arg t)) := by
  have h := fast_id (α:=Input)
  have hk := read_field h.fst (fun x => (cap_bound x).1)
  have hl := read_field h.snd.fst (fun x => (cap_bound x).2.1)
  have hb := read_field h.snd.snd.fst (fun x => (cap_bound x).2.2.1)
  have hn := read_field h.snd.snd.snd.fst (fun x => (cap_bound x).2.2.2)
  have hd := h.snd.snd.snd.snd.apply (u:=fun t : Input × ℕ => t.1) read_input
  exact tuple hk (tuple hl (tuple hb (tuple hn (tuple hd read_p))))

def emit (F : Writer) (a : Arg) : Tape :=
  basisTape F a.1.val a.2.1.val a.2.2.1.val a.2.2.2.1.val a.2.2.2.2.1 a.2.2.2.2.2.val

theorem emit_fast {F : Writer} (hf : Sound F) : Fast (emit F) := by
  have h := fast_id (α:=Arg)
  exact basis_fast hf (Small.of_fast h.fst) (Small.of_fast h.snd.fst)
    (Small.of_fast h.snd.snd.fst) (Small.of_fast h.snd.snd.snd.fst) h.snd.snd.snd.snd.fst
    (Small.of_fast h.snd.snd.snd.snd.snd)

theorem emit_correct {F : Writer} (hf : Sound F) (t : Input × ℕ) :
    SmallEraseTM.Stream t.2 (program t.1) (emit F (arg t)) := by
  by_cases h : count t.1 = 0
  · have he := List.eq_nil_of_length_eq_zero ((program_count t.1).trans h)
    rw [he]
    simp only [emit,arg,cap,if_pos h,basisTape,Nat.zero_add,List.range_zero,List.flatMap_nil]
    exact SmallEraseTM.Stream.empty _ _
  · simp only [emit,arg,cap,if_neg h]
    exact basis_stream hf _ _ _ _ _ _

theorem uniform : Generation.Uniform parameters size program := by
  obtain ⟨F,hf⟩ := writer_exists
  have hw := (fast_unsigned.comp fast_size).apply (u:=fun t : Input × ℕ => t.1) read_input
  have he := (emit_fast hf).apply (u:=arg) parse_arg
  apply (uniform_iff _ _).mpr
  refine ⟨_,hw.append he,?_⟩
  intro t
  obtain ⟨ts,h₁,h₂⟩ := emit_correct hf t
  exact ⟨ts,h₁,congrArg (fun s => unsigned (size t.1) ++ s) h₂⟩

theorem inverse_uniform : Generation.Uniform parameters size (fun x => dagger (program x)) :=
  TMAdjoint.uniform_dagger uniform

end FourierSchur.OriginalAlphabet.Hot.Basis

end
end

-- Small Uniform Outer Rows
section

/-! # Sequential clean probes on a common input with a reusable row workspace -/
set_option autoImplicit false
set_option maxHeartbeats 190000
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

variable {H d r : ℕ}

def checkAddr (n : ℕ) (j : Fin (d+1)) := n+1+j.val

theorem check_input (n : ℕ) (j : Fin (d+1)) : 0+n ≤ checkAddr n j := by
  unfold checkAddr;omega

theorem check_work (h : d+4+a ≤ H) (n : ℕ) (j : Fin (d+1)) :
    checkAddr n j+3+(1+a) ≤ n+(1+H) := by
  unfold checkAddr;omega

def checkBit (h : d+4+a ≤ H) (n : ℕ) (j : Fin (d+1)) : Fin (n+(1+H)) :=
  ⟨checkAddr n j,by have := check_work h n j;omega⟩

theorem check_zone (h : d+4+a ≤ H) (n : ℕ) (j : Fin (d+1)) :
    checkAddr n j ≤ (checkBit h n j).val ∧ (checkBit h n j).val < checkAddr n j+3 :=
  ⟨le_rfl,by unfold checkBit;dsimp;omega⟩

def outerStep (h : d+4+a ≤ H) (T : ℕ → Circuit (n+(1+a))) (j : ℕ) :=
  probe (check_input n (item d j)) (check_work h n (item d j))
    (checkBit h n (item d j)) (check_zone h n (item d j)) (T j)

def outerRows (h : d+4+a ≤ H) (T : ℕ → Circuit (n+(1+a))) (r : ℕ) :=
  (List.range r).flatMap (outerStep h T)

def Seen (h : d+4+a ≤ H) (f : ℕ → Bits n → Bool) (x : Bits n) (r : ℕ) (v : Bits (n+(1+H))) :=
  (∀ i : Fin n, v (left _ _ i) = x i) ∧
  v (wire n H) = false ∧
  (∀ i : Fin (d+1), i.val < r → v (checkBit h n i) = f i.val x) ∧
  ∀ i, n+1+r ≤ i.val → v i = false

theorem seen_base (h : d+4+a ≤ H) (f : ℕ → Bits n → Bool) (x : Bits n) :
    Seen h f x 0 (join x (zeros (1+H))) :=
  ⟨join_left _ _,join_right _ _ _,fun _ hi => (Nat.not_lt_zero _ hi).elim,
   fun i hi => bank_zero x i (by omega)⟩

variable {T : ℕ → Circuit (n+(1+a))} {f : ℕ → Bits n → Bool}
theorem seen_step {h : d+4+a ≤ H} (hr : r < d+1) (hT : Sets (f r) (T r))
    {x : Bits n} {v : Bits (n+(1+H))} (hs : Seen h f x r v) :
    ∃ y, run (outerStep h T r) (ket v) = ket y ∧ Seen h f x (r+1) y := by
  have hi : (item d r).val = r := min_eq_left (by omega)
  have hj : (checkBit h n (item d r)).val = n+1+r := by
    change n+1+(item d r).val = _
    rw [hi]
  have hv := probe_run (check_input n (item d r)) (check_work h n (item d r))
    (checkBit h n (item d r)) (check_zone h n (item d r)) hT v x
    (fun j i he => (congrArg v (show i = left _ _ j from Fin.ext (by
      change i.val = j.val;omega))).trans (hs.1 _))
    (fun i he => hs.2.2.2 i (by unfold checkAddr at he;omega)) (hs.2.2.2 _ hj.ge)
  refine ⟨_,hv,?_,?_,?_,?_⟩
  · intro i
    have hne : left n (1+H) i ≠ checkBit h n (item d r) := by
      intro e
      have hu : i.val = (checkBit h n (item d r)).val := congrArg Fin.val e
      omega
    rw [Function.update_of_ne hne]
    exact hs.1 i
  · have hne : wire n H ≠ checkBit h n (item d r) := by
      intro e
      have hu : n = (checkBit h n (item d r)).val := congrArg Fin.val e
      omega
    rw [Function.update_of_ne hne]
    exact hs.2.1
  · intro i hlt
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt|he
    · have hne : checkBit h n i ≠ checkBit h n (item d r) := by
        intro e
        have hu : n+1+i.val = (checkBit h n (item d r)).val := congrArg Fin.val e
        omega
      rw [Function.update_of_ne hne]
      exact hs.2.2.1 i hlt
    · rw [show i = item d r from Fin.ext (he.trans hi.symm),Function.update_self,hi]
  · intro i hlt
    have hne : i ≠ checkBit h n (item d r) := fun e => by subst i;omega
    rw [Function.update_of_ne hne]
    exact hs.2.2.2 _ (by omega)

theorem outerRows_run (h : d+4+a ≤ H) (hT : ∀ j, Sets (f j) (T j))
    (x : Bits n) (hr : r ≤ d+1) :
    ∃ y, run (outerRows h T r) (ket (join x (zeros (1+H)))) = ket y ∧ Seen h f x r y := by
  induction r with
  | zero => exact ⟨_,rfl,seen_base h f x⟩
  | succ r ih =>
    obtain ⟨v,hv,ev⟩ := ih (by omega)
    obtain ⟨y,hy,ey⟩ := seen_step (T:=T) (by omega : r < d+1) (hT r) ev
    refine ⟨y,?_,ey⟩
    rw [outerRows,List.range_succ,List.flatMap_append,List.flatMap_singleton,run_append,
      ← outerRows,hv,hy]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Response Cost
section

/-! # Width and cost of a reversible response-table query with one row per tested cell -/
set_option autoImplicit false
set_option maxHeartbeats 225000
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

open SmallValid (flagPrice Raw Chunks)
open BitCircuit (width)
def replyScratch (k m n : ℕ) :=
  area m n+3+(1+foldRoom m n)+16*flagPrice k (m+1)
def replyFee (k m n : ℕ) := (n+1)*(192*flagPrice k (m+1)+(m+1))
def replyLimit (k m n : ℕ) := replyFee k m n+2*(38*area m n)+1

theorem flag_fast {s r : ℕ → ℕ} (hs : Fast s) (hr : Fast r) :
    Fast (fun q => flagPrice (s q) (r q)) := by
  simp only [flagPrice,SmallValid.lookupPrice,SmallValid.depth_eq,SparseLookup.rate]
  have hi := index_fast.comp hs
  have h := nprod (fast_const 10000000) (npow (nplus (nplus hi hi) (fast_const 1)) 3)
  exact nplus (nplus (nprod hr (nplus (nprod (fast_const 6) hi) (fast_const 6)))
    (nprod (nplus hr hr) h)) (nprod hr (nprod (fast_const 24) (nplus hi (fast_const 1))))

theorem replyScratch_fast {s r v : ℕ → ℕ} (hs : Fast s) (hr : Fast r) (hv : Fast v) :
    Fast (fun q => replyScratch (s q) (r q) (v q)) :=
  nplus (nplus (nplus (area_fast hr hv) (fast_const 3))
    (nplus (fast_const 1) (foldRoom_fast hr hv)))
    (nprod (fast_const 16) (flag_fast hs (succ_fast.comp hr)))

theorem responses_realize (c : Chunks k (n+1) (m+1)) (hm : m+1 ≤ k) (i : ℕ) :
    SmallBatch.Realizes (responsesAt c i) (16*flagPrice k (m+1)) (replyFee k m n) := by
  have h (j : Fin (n+1)) : BitCircuit.HasCost (fun z : Raw k => responsesAt c i z j)
      (flagPrice k (m+1)) :=
    SmallValid.flag_cost c (SmallValid.read_cost _ _) (SmallValid.read_cost _ _)
      (Nat.succ_pos m) hm (SmallValid.mode (ruleAt i)) (chunkAt n i) j
  have he : width (Fin (m+1) → Bool) = m+1 := by
    rw [BitCircuit.width_function,Fintype.card_fin]
    exact Nat.mul_one _
  have h' := SmallBatch.batch (f:=fun j z => responsesAt c i z j)
    (fun j => SmallBatch.of_cost (h j))
  rw [he] at h'
  exact h'

abbrev ReplyGate (k m n : ℕ) := Circuit (labelBits k+(1+replyScratch k m n))
def ReplyCorrect (c : Chunks k (n+1) (m+1)) (i : ℕ) (U : ReplyGate k m n) :=
  U.length ≤ replyFee k m n ∧ Records (responsesAt c i) U

theorem reply_exists (c : Chunks k (n+1) (m+1)) (hm : m+1 ≤ k) (i : ℕ) :
    ∃ U, ReplyCorrect c i U :=
  record_exists (responses_realize c hm i)
    (H:=replyScratch k m n) (by unfold replyScratch;omega)

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Basis Control
section

/-! # The set bit controls a single two-wire Hadamard on each group bit -/
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 790000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.PulseGrid
open Model NandCompiler BitCircuit Finset BinaryQFT HaarLoops HaarDynamics
open Control (place flat split_pack place_run)
open scoped Classical Matrix
variable {k l g r b t n : ℕ}

open Control (nest last promote)

def markedH : Circuit 2 :=
  Control.pairGate (Equiv.sumEmpty _ (Fin 0))
    (multiplex (flat 1 1) (fun s => if s 0 then hadamard else LinearIsometryEquiv.refl _ _))

theorem markedH_run (ψ : Space 2) (v : Bits 1) :
    split (flat 1 1) (run markedH ψ) v =
      if v 0 then hadamard (split (flat 1 1) ψ v) else split (flat 1 1) ψ v := by
  have he (U : UnitaryOn 2) : extend (Equiv.sumEmpty _ (Fin 0)) U ψ = U ψ := by
    have h := extend_block (Equiv.sumEmpty (Fin 2) (Fin 0)) U ψ (fun _ => false)
    rw [whole_split,whole_split] at h
    exact h
  rw [markedH,Control.pairGate_run,he,multiplex_block]
  split <;> rfl

def conditionBit (i : Fin b) : Circuit (b+1) :=
  place (promote (nest (flat b 1) (localLayout (oneWire i))) (last _)) markedH

theorem conditionBit_run (i : Fin b) (ψ : Space (b+1)) (v : Bits 1) :
    split (flat b 1) (run (conditionBit i) ψ) v =
      if v 0 then (hGate i).act (split (flat b 1) ψ v) else split (flat b 1) ψ v := by
  let e := localLayout (oneWire i)
  apply (split e).injective
  apply PiLp.ext
  intro u
  rw [← Control.split_nest]
  have hh := Control.promote_control (nest (flat b 1) e) (last _) hadamard true
    markedH markedH_run ψ (Control.pack (flat _ 1) v u)
  unfold conditionBit
  unfold e at hh ⊢
  rw [hh]
  change (if Control.pack (flat _ 1) v u (flat _ 1 (.inr 0)) = true then _ else _) = _
  rw [Control.pack_right,Control.split_nest]
  split
  · exact (extend_block e hadamard _ u).symm
  · rfl

def conditionList : List (Fin b) → Circuit (b+1)
  | [] => []
  | i :: is => conditionList is ++ conditionBit i

theorem conditionList_length (is : List (Fin b)) : (conditionList is).length = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [conditionList,append_cost,ih,conditionBit,Control.place_length]
    rfl

theorem conditionList_run (is : List (Fin b)) (ψ : Space (b+1)) (v : Bits 1) :
    split (flat b 1) (run (conditionList is) ψ) v =
      if v 0 then run (transformBits is) (split (flat b 1) ψ v) else split (flat b 1) ψ v := by
  induction is with
  | nil => split <;> rfl
  | cons i is ih =>
    rw [conditionList,run_append,conditionBit_run,ih,transformBits,run_append]
    split <;> rfl

def setChange (b : ℕ) (array : Bool) : Circuit (b+1) :=
  if array then conditionList (List.finRange b) else place (last b) Flip.circuit

theorem set_length (b : ℕ) (array : Bool) : (setChange b array).length =
    if array then b else 1 := by
  unfold setChange
  split
  · rw [conditionList_length,List.length_finRange]
  · rw [Control.place_length,Flip.circuit_length]

def setAddress (hg : g = 2^b) (s : Fin 2) (x : Fin g) :=
  Control.pack (flat b 1) (addressBits (g:=2) (b:=1) rfl s) (addressBits hg x)

theorem set₁_entry (hg : g = 2^b) (u v : Fin 2) (x y : Fin g) :
    run (setChange b false) (ket (setAddress hg u x)) (setAddress hg v y) =
      if y = x then if v = u then 0 else 1 else 0 := by
  let e : Layout (b+1) 1 b := GridFlagAux.turn (flat b 1)
  have he (s : Fin 2) (t : Fin g) :
      setAddress hg s t = Control.pack e (addressBits hg t) (addressBits (b:=1) rfl s) :=
    (GridFlagAux.pack_turn _ _ _).symm
  rw [he,he,← split_pack]
  change split e (run (place e Flip.circuit) _) _ _ = _
  simp only [place_run,GridFlagAux.split_ket,(addressBits hg).injective.eq_iff,Flip.run_circuit]
  split
  · exact (Flip.flip_entry _ _).trans (by simp only [(addressBits (g:=2) (b:=1) rfl).injective.eq_iff])
  · rw [map_zero]; rfl

theorem set₂_entry (hg : g = 2^b) (u v : Fin 2) (x y : Fin g) :
    run (setChange b true) (ket (setAddress hg u x)) (setAddress hg v y) =
      if v = u then if v = 0 then if y = x then 1 else 0 else FockCoupling.walsh y x
      else 0 := by
  rw [setChange,if_pos rfl,setAddress,setAddress,← split_pack,conditionList_run,
    GridFlagAux.split_ket]
  simp only [(addressBits (b:=1) (g:=2) rfl).injective.eq_iff]
  by_cases hv : v = u
  · subst u
    simp only [ite_true]
    have hd : addressBits (g:=2) (b:=1) rfl v 0 = true ↔ v ≠ 0 := by
      rw [address_digit]; fin_cases v <;> decide
    by_cases h : v = 0
    · rw [if_neg (mt hd.mp (not_not.mpr h)),if_pos h]
      simp [ket,(addressBits hg).injective.eq_iff]
    rw [if_pos (hd.mpr h),if_neg h,walsh_entry]
  simp only [if_neg hv]
  split <;> simp

end FourierSchur.PulseGrid

end
end

-- Small Uniform Outer Test
section

/-! # One final all-success test, its physical gate count and its uniform printer -/
set_option autoImplicit false
set_option maxHeartbeats 190000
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

variable {H d G : ℕ} {T : ℕ → Circuit (n+(1+a))} {f : ℕ → Bits n → Bool}

def outerTest (h : d+4+a ≤ H) (h' : d+1+3+(1+(d+1)) ≤ H)
    (T : ℕ → Circuit (n+(1+a))) :=
  outerRows h T (d+1) ++ headTest h' n (foldGate true d)

theorem outerTest_sets (h : d+4+a ≤ H) (h' : d+1+3+(1+(d+1)) ≤ H)
    (hT : ∀ j, Sets (f j) (T j)) {g : Bits n → Bool}
    (hg : ∀ x, (∀ i : Fin (d+1), f i.val x = true) ↔ g x = true) :
    Sets g (outerTest h h' T) := by
  intro x
  obtain ⟨v,hv,e⟩ := outerRows_run h hT x le_rfl
  let y : Bits (d+1) := fun i => f i.val x
  have he := head_run h' (foldGate_sets true d) (v:=v) (x:=y) e.2.1 (fun i j hj =>
    (congrArg v (show j = checkBit h n i from Fin.ext hj)).trans (e.2.2.1 i i.isLt)) e.2.2.2
  have hf : matchBits true y = g x := by
    apply Bool.eq_iff_iff.mpr
    rw [matchBits,decide_eq_true_eq]
    exact hg x
  rw [hf] at he
  refine ⟨Function.update v (wire n H) (g x),?_,Function.update_self _ _ _⟩
  rw [outerTest,run_append,hv,he]

def outerLimit (d G : ℕ) := (d+1)*(2*G+1)+2*(1+(d+1)*7)+1

theorem outerTest_cost (h : d+4+a ≤ H) (h' : d+1+3+(1+(d+1)) ≤ H)
    (hT : ∀ j, (T j).length ≤ G) :
    (outerTest h h' T).length ≤ outerLimit d G := by
  have hs (r : ℕ) : (outerRows h T r).length ≤ r*(2*G+1) := by
    induction r with
    | zero => exact Nat.zero_le _
    | succ r ih =>
      rw [outerRows,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,
        ← outerRows,Nat.succ_mul,outerStep,probe_length]
      exact Nat.add_le_add ih (by have := hT r;omega)
  rw [outerTest,List.length_append,head_length,outerLimit]
  have := hs (d+1)
  have := foldGate_length true d
  omega

theorem uniform_outerTest {s w r v : ℕ → ℕ} (hs : Fast s) (hw : Fast w) (hr : Fast r)
    (h : ∀ q, r q+4+v q ≤ w q) (h' : ∀ q, r q+1+3+(1+(r q+1)) ≤ w q)
    {A : ∀ q, ℕ → Circuit (s q+(1+v q))}
    (ha : Uniform parameters (fun z => s z.unpair.1+(1+v z.unpair.1)) (indexed A)) :
    Uniform parameters (fun q => s q+(1+w q)) (fun q => outerTest (h q) (h' q) (A q)) := by
  have hN := nplus hs (nplus (fast_const 1) hw)
  have hi := min_fast.comp (TMPair.unpair.snd.pair (hr.comp TMPair.unpair.fst))
  have ho := nplus (succ_fast.comp (hs.comp TMPair.unpair.fst)) hi
  have hp := uniform_probe ha (fast_const 0) (hs.comp TMPair.unpair.fst) ho (hN.comp TMPair.unpair.fst)
    (fun z => check_input (s z.unpair.1) (item (r z.unpair.1) z.unpair.2))
    (fun z => check_work (h z.unpair.1) (s z.unpair.1) (item (r z.unpair.1) z.unpair.2))
    (fun z => checkBit (h z.unpair.1) (s z.unpair.1) (item (r z.unpair.1) z.unpair.2))
    (fun z => check_zone (h z.unpair.1) (s z.unpair.1) (item (r z.unpair.1) z.unpair.2)) ho
  refine TMAdjoint.uniform_append
    (uniform_range (fun q => outerStep (h q) (A q)) hN (succ_fast.comp hr) ?_ hp)
    (uniform_headTest hs hw (succ_fast.comp hr) h' (uniform_foldGate (fast_const true) hr))
  intro q
  have he := row_count (outerStep (h q) (A q)) (List.range (r q+1))
    (fun i _ => by rw [outerStep,probe_length];omega)
  rwa [List.length_range] at he

end FourierSchur.SmallUniform

end
end

-- Small Uniform Response Row
section

/-! # A physical lookup, fold and copy for each chunk of the two input paths -/
set_option autoImplicit false
set_option maxHeartbeats 220000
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

open SmallValid (flagPrice Raw Chunks raw_surjective)
open BitCircuit (width)

theorem reply_room (k m n : ℕ) : area m n+3+(1+foldRoom m n) ≤ replyScratch k m n :=
  Nat.le_add_right _ _

def responseRow (k m n i : ℕ) (U : ReplyGate k m n) : ReplyGate k m n :=
  U ++ headTest (reply_room k m n) (labelBits k) (foldCheck (ruleBit i) m n)

def responseRead (c : Chunks k (n+1) (m+1)) (i : ℕ) (x : Bits (labelBits k)) :=
  responseFlag c i (raw_surjective k x).choose

theorem responseRow_cost {c : Chunks k (n+1) (m+1)} {i : ℕ} {U : ReplyGate k m n}
    (h : ReplyCorrect c i U) : (responseRow k m n i U).length ≤ replyLimit k m n := by
  rw [responseRow,List.length_append,head_length,replyLimit]
  have := h.1
  have := foldCheck_cost (ruleBit i) m n
  omega

theorem responseRow_sets {c : Chunks k (n+1) (m+1)} {i : ℕ} {U : ReplyGate k m n}
    (h : ReplyCorrect c i U) : Sets (responseRead c i) (responseRow k m n i U) := by
  intro x
  let z : Raw k := (raw_surjective k x).choose
  have hz : BitCircuit.code z = x := (raw_surjective k x).choose_spec
  obtain ⟨v,hv,h₀,h₁,h₂⟩ := h.2 z
  have he := head_run (reply_room k m n) (N:=labelBits k)
    (foldCheck_sets (ruleBit i) m n) (v:=v) (x:=packedRows (responsesAt c i z)) h₀ h₁ h₂
  refine ⟨Function.update v (wire (labelBits k) (replyScratch k m n)) (responseRead c i x),?_,?_⟩
  · rw [responseRow,run_append,show join x (zeros (1+replyScratch k m n)) =
        join (BitCircuit.code z) (zeros (1+replyScratch k m n)) by rw [hz],hv]
    exact he
  · exact Function.update_self _ _ _

theorem responses_all (c : Chunks k (n+1) (m+1)) (hc : SmallValid.Covers c)
    (x : Bits (labelBits k)) :
    (∀ i : Fin (7*(n+1)), responseRead c i.val x = true) ↔
      SmallLayer.isWord (BitCircuit.code ∘ (SmallValid.label (k:=k))) x = true := by
  rw [SmallBatch.word_iff]
  have he := response_valid c hc (raw_surjective k x).choose
  rw [(raw_surjective k x).choose_spec] at he
  exact he

theorem uniform_responseRow {s r v i : ℕ → ℕ} {U : ∀ q, ReplyGate (s q) (r q) (v q)}
    (hs : Fast s) (hr : Fast r) (hv : Fast v) (hi : Fast i)
    (hU : Uniform parameters (fun q => labelBits (s q)+(1+replyScratch (s q) (r q) (v q))) U) :
    Uniform parameters (fun q => labelBits (s q)+(1+replyScratch (s q) (r q) (v q)))
      (fun q => responseRow (s q) (r q) (v q) (i q) (U q)) :=
  TMAdjoint.uniform_append hU (uniform_headTest (labelBits_fast.comp hs)
    (replyScratch_fast hs hr hv) (area_fast hr hv) (fun q => reply_room (s q) (r q) (v q))
    (uniform_foldCheck (ruleBit_fast.comp hi) hr hv))

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Basis Letter
section

/-! # Letter registers in the order offset, group, set, from low to high -/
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

open HaarPulse

def highLayout (h : n = t+(b+1)) : Layout n (b+1) t :=
  (GridFlagAux.turn (flat t (b+1))).trans (finCongr h.symm)

theorem high_number (h : n = t+(b+1)) (u : Bits t) (x : Bits (b+1)) :
    number (Control.pack (highLayout h) u x) = number u + 2^t * number x := by
  subst n
  change number (Control.pack (GridFlagAux.turn (flat t (b+1))) u x) = _
  rw [GridFlagAux.pack_turn,MPSCoordinates.number_pair]

theorem letter_width (hg : g = 2^b) (hr : r = 2^t) :
    width (Letter g r) = t+(b+1) := by
  change Nat.clog 2 (2*(g*r)) = _
  rw [hg,hr,← pow_add,← pow_succ',Nat.clog_pow _ _ (by decide)]
  omega

theorem number_fin {d : ℕ} (x : Fin d) : number (code x) = x.val := by
  change number (code (RoutingCircuit.toBits x)) = _
  rw [← GridFlagAux.bitvec_toNat,GridFlagAux.bitvec_code,RoutingCircuit.toBits_val]

theorem letter_code (hg : g = 2^b) (hr : r = 2^t) (s : Fin 2) (i : Fin g) (j : Fin r) :
    code (letterIndex (s,i,j)) = Control.pack (highLayout (letter_width hg hr))
      (addressBits hr j) (setAddress hg s i) := by
  apply number_injective
  rw [number_fin,high_number,setAddress,MPSCoordinates.number_pair,address_number,address_number,
    address_number]
  change j.val + r*i.val + (g*r)*s.val = j.val + 2^t * (i.val + 2^b*s.val)
  rw [← hr,← hg]
  ring

def letterCircuit (hg : g = 2^b) (hr : r = 2^t) (a : Bool) :
    Circuit (width (Letter g r)) :=
  place (highLayout (letter_width hg hr)) (setChange b a)

theorem letter_length (hg : g = 2^b) (hr : r = 2^t) (a : Bool) :
    (letterCircuit hg hr a).length = if a then b else 1 := by
  rw [letterCircuit,Control.place_length,set_length]

theorem letter_at (hg : g = 2^b) (hr : r = 2^t) (a : Bool)
    (u v : Fin 2) (x y : Fin g) (j k : Fin r) :
    run (letterCircuit hg hr a) (ket (code (letterIndex (u,x,j)))) (code (letterIndex (v,y,k))) =
      if k = j then run (setChange b a) (ket (setAddress hg u x)) (setAddress hg v y)
      else 0 := by
  rw [letter_code hg hr,letter_code hg hr,← split_pack,letterCircuit,place_run,GridFlagAux.split_ket]
  simp only [(addressBits hr).injective.eq_iff]
  split
  · rfl
  · rw [map_zero]; rfl

theorem letter_block (hg : g = 2^b) (hr : r = 2^t) (a : Bool)
    (x y : FockBasis.Alphabet g r) :
    run (letterCircuit hg hr a) (ket (code (PaddedPhysical.full g r x)))
      (code (PaddedPhysical.full g r y)) =
        (if a then FockBasis.M₂ ℂ g r else FockBasis.M₁ ℂ g r) y x := by
  change run _ (ket (code (letterIndex (PaddedPhysical.sums g r x))))
    (code (letterIndex (PaddedPhysical.sums g r y))) = _
  cases a <;> cases x with
  | inl x | inr x =>
    cases y with
    | inl y | inr y =>
      obtain ⟨u,j⟩ := x
      obtain ⟨v,k⟩ := y
      simp only [PaddedPhysical.sums,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,letter_at,
        set₁_entry,set₂_entry]
      by_cases hj : k = j <;> by_cases hu : v = u <;>
        simp [FockBasis.M₁,FockBasis.M₂,FockBasis.W,hj,hu,
          FockWalsh.walsh_real] <;>
        first | exact FockWalsh.walsh_symm _ _ | simp [Ne.symm hj]

theorem letter_chosen (hg : g = 2^b) (hr : r = 2^t) (dual : Bool) (q : PulseChoice)
    (x y : Letter g r) :
    run (letterCircuit hg hr q.2.1) (ket (code x)) (code y) =
      (chosen r ⟨b,hg⟩ dual q).change.val y x := by
  obtain ⟨x,rfl⟩ := (PaddedPhysical.full g r).surjective x
  obtain ⟨y,rfl⟩ := (PaddedPhysical.full g r).surjective y
  obtain ⟨w,a,m,i⟩ := q
  rw [PaddedPhysical.chosen_blocks,letter_block]

theorem chosen_real (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (q : PulseChoice) (x y : Letter g r) :
    star ((chosen r hg dual q).change.val y x) = (chosen r hg dual q).change.val y x := by
  obtain ⟨x,rfl⟩ := (PaddedPhysical.full g r).surjective x
  obtain ⟨y,rfl⟩ := (PaddedPhysical.full g r).surjective y
  obtain ⟨w,a,m,i⟩ := q
  rw [PaddedPhysical.chosen_blocks]
  cases a <;> cases x <;> cases y <;>
    simp [FockBasis.M₁,FockBasis.M₂,FockBasis.W,Matrix.one_apply,FockWalsh.walsh_real,apply_ite star]

end FourierSchur.PulseGrid

end
end

-- Small Uniform Path Budget
section

/-! # Charging the clean path checker to the original width and gate budgets -/
set_option autoImplicit false
set_option maxHeartbeats 240000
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

open SmallValid (scratch gates flagPrice spanSize blocks)
open SmallLayer (pathRoom pathCost)

def lastRule (n : ℕ) := 7*n+6

theorem lastRule_succ (n : ℕ) : lastRule n + 1 = 7*(n+1) := by unfold lastRule; omega

theorem lastRule_fast {r : ℕ → ℕ} (hr : Fast r) : Fast (fun q => lastRule (r q)) :=
  nplus (nprod (fast_const 7) hr) (fast_const 6)

theorem replyFits (k m n : ℕ) :
    lastRule n+4+replyScratch k m n ≤ scratch k (n+1) (m+1) := by
  unfold lastRule replyScratch area foldRoom scratch SmallBatch.work
  have h : max m n ≤ m+n := by omega
  linarith only [h,Nat.zero_le (m*n),Nat.zero_le m,Nat.zero_le n]

theorem lastFits (k m n : ℕ) :
    lastRule n+1+3+(1+(lastRule n+1)) ≤ scratch k (n+1) (m+1) := by
  unfold lastRule scratch SmallBatch.work
  linarith only [Nat.zero_le (m*n),Nat.zero_le m,Nat.zero_le n,Nat.zero_le (flagPrice k (m+1))]

theorem checkerFits (k m n : ℕ) :
    outerLimit (lastRule n) (replyLimit k m n) ≤ gates k (n+1) (m+1) := by
  unfold outerLimit lastRule replyLimit replyFee area gates SmallBatch.cost
  generalize flagPrice k (m+1) = p
  linarith only [Nat.zero_le (n^2*m), Nat.zero_le (n*m), Nat.zero_le (n^2*p),
    Nat.zero_le (n*p), Nat.zero_le p, Nat.zero_le m,Nat.zero_le (n^2),Nat.zero_le n]

def lastStep (k : ℕ) := lastRule (subCols k)
def checkScratch (k : ℕ) := replyScratch k (subRows k) (subCols k)

theorem lastStep_fast : Fast lastStep := lastRule_fast subCols_fast
theorem checkScratch_fast : Fast checkScratch := replyScratch_fast fast_id subRows_fast subCols_fast

theorem checkerSpace (k : ℕ) : lastStep k + 4 + checkScratch k ≤ pathRoom k := by
  apply (replyFits k (subRows k) (subCols k)).trans
  rw [subCols_eq,subRows_eq]
  exact SmallValid.chunks_space k

theorem lastSpace (k : ℕ) : lastStep k+1+3+(1+(lastStep k+1)) ≤ pathRoom k := by
  apply (lastFits k (subRows k) (subCols k)).trans
  rw [subCols_eq,subRows_eq]
  exact SmallValid.chunks_space k

theorem checkerBudget (k : ℕ) :
    outerLimit (lastStep k) (replyLimit k (subRows k) (subCols k)) ≤ pathCost k := by
  apply (checkerFits k (subRows k) (subCols k)).trans
  rw [subCols_eq,subRows_eq]
  exact SmallValid.chunks_cost k

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Basis Tensor
section

/-! # Tensor powers in the actual word layout used by the paired data register -/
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

open Tableaux GridTensorCore HighestWeight
variable {d : ℕ}

def letterWires (k d : ℕ) :
    GridTensorCore.Wires (fun _ : Fin k => width (Fin d)) (width (Word k d)) :=
  (Equiv.sigmaEquivProd _ _).trans (loc (Fin k) (width (Fin d)))

theorem read_word (x : Word k d) (i : Fin k) :
    read (letterWires k d) (code x) i = code (x i) := by
  funext j
  exact code_loc x i j

def siteWires (d : ℕ) (i : Fin k) : Fin (width (Fin d)) ↪ Fin (width (Word k d)) :=
  ⟨fun j => loc (Fin k) _ (i,j),fun _ _ h => congrArg Prod.snd ((loc (Fin k) _).injective h)⟩

def siteList (d : ℕ) (C : Circuit (width (Fin d))) :
    List (Fin k) → Circuit (width (Word k d))
  | [] => []
  | i :: is => siteList d C is ++ place (localLayout (siteWires d i)) C

theorem siteList_length (d : ℕ) (C : Circuit (width (Fin d))) (is : List (Fin k)) :
    (siteList d C is).length = is.length * C.length := by
  induction is with
  | nil => simp [siteList]
  | cons i is ih =>
    rw [siteList,append_cost,Control.place_length,ih,List.length_cons,add_mul,one_mul]

theorem site_action (d : ℕ) (C : Circuit (width (Fin d))) (is : List (Fin k)) (hd : is.Nodup)
    (u : Fin k → Space (width (Fin d))) :
    run (siteList d C is) (state (letterWires k d) u) =
      state (letterWires k d) (fun i => if i ∈ is then run C (u i) else u i) := by
  induction is with
  | nil => simp [siteList,Model.run]
  | cons i is ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hd
    rw [siteList,run_append,ih ht]
    let v := fun j => if j ∈ is then run C (u j) else u j
    have h := placed (letterWires k d) v i (localLayout (siteWires d i))
      (fun j => layout_active (siteWires d i) j) C
    refine h.trans (congrArg (state (letterWires k d)) ?_)
    funext j
    by_cases hj : j = i
    · subst j; simp [v,hi]
    · simp [v,hj]

def tensorSites (k d : ℕ) (C : Circuit (width (Fin d))) : Circuit (width (Word k d)) :=
  siteList d C (List.finRange k)

theorem tensor_length (k d : ℕ) (C : Circuit (width (Fin d))) :
    (tensorSites k d C).length = k * C.length := by
  rw [tensorSites,siteList_length,List.length_finRange]

theorem tensor_at (U : Haar.Mat d) (C : Circuit (width (Fin d)))
    (h : ∀ x y : Fin d, run C (ket (code x)) (code y) = U y x)
    (x y : Word k d) :
    run (tensorSites k d C) (ket (code x)) (code y) = powerMatrix k U y x := by
  rw [← OriginalAlphabet.product_ket (letterWires k d) (code x),
    tensorSites,site_action _ _ _ (List.nodup_finRange k),state_at]
  simp only [List.mem_finRange,if_true,read_word,h,powerMatrix,Matrix.of_apply,Branching.tensorPower]

def pairedCircuit (k l d : ℕ) (C D : Circuit (width (Fin d))) :
    Circuit (width (Word k d × Word l d)) :=
  let e := flat (width (Word k d)) (width (Word l d))
  place e (tensorSites k d C) ++ place (GridFlagAux.turn e) (tensorSites l d D)

theorem pair_length (k l d : ℕ) (C D : Circuit (width (Fin d))) :
    (pairedCircuit k l d C D).length = k * C.length + l * D.length := by
  simp only [pairedCircuit,append_cost,Control.place_length,tensor_length]

theorem pair_coeff {m : ℕ} (C : Circuit n) (D : Circuit m) (x y : Bits n) (u v : Bits m) :
    let e := flat n m
    run (place e C ++ place (GridFlagAux.turn e) D) (ket (Control.pack e u x))
      (Control.pack e v y) = run C (ket x) y * run D (ket u) v := by
  intro e
  rw [run_append,← GridFlagAux.pack_turn e y v,← split_pack,place_run]
  have he : split (GridFlagAux.turn e) (run (place e C) (ket (Control.pack e u x))) y =
      run C (ket x) y • ket u := by
    apply PiLp.ext
    intro t
    rw [split_pack,GridFlagAux.pack_turn,← split_pack,place_run,GridFlagAux.split_ket,
      PiLp.smul_apply,smul_eq_mul]
    by_cases ht : t = u <;> simp [ht,ket]
  rw [he,map_smul,PiLp.smul_apply,smul_eq_mul]

theorem pair_at (U T : Haar.Mat d) (C D : Circuit (width (Fin d)))
    (hC : ∀ x y : Fin d, run C (ket (code x)) (code y) = U y x)
    (hD : ∀ x y : Fin d, run D (ket (code x)) (code y) = T y x)
    (x y : Word k d × Word l d) :
    run (pairedCircuit k l d C D) (ket (code x)) (code y) =
      powerMatrix k U y.1 x.1 * powerMatrix l T y.2 x.2 := by
  obtain ⟨x,u⟩ := x
  obtain ⟨y,v⟩ := y
  rw [GridFlagAux.code_pack,GridFlagAux.code_pack,pairedCircuit]
  exact (pair_coeff _ _ _ _ _ _).trans (congrArg₂ (·*·)
    (tensor_at U C hC x y) (tensor_at T D hD u v))

end FourierSchur.PulseGrid

end
end

-- Small Uniform Path From
section

/-! # Complete two-path circuit, using the same local table query for both stage sizes -/
set_option autoImplicit false
set_option maxHeartbeats 255000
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

open SmallValid (flagPrice Raw Chunks raw_surjective)
open SmallLayer (pathRoom)
open BitCircuit (width)

abbrev QueryList (k : ℕ) := ℕ → ReplyGate k (subRows k) (subCols k)
abbrev QueryLists := ∀ k, QueryList k

def QueryValid (U : QueryLists) : Prop :=
  ∀ k, ∀ hk : 0 < k, ∀ i, ReplyCorrect (blocksOf hk) i (U k i)

def QueryGenerated (U : QueryLists) : Prop :=
  Uniform parameters (fun z => labelBits z.unpair.1+(1+checkScratch z.unpair.1)) (indexed U)

theorem queries_exist : ∃ U, QueryValid U := by
  let h (k : ℕ) (hk : 0 < k) (i : ℕ) := reply_exists (blocksOf hk)
    (show subRows k+1 ≤ k by rw [subRows_eq]; exact SmallValid.span_le hk) i
  let U : QueryLists := fun k i => if hk : 0 < k then (h k hk i).choose else []
  refine ⟨U,fun k hk i => ?_⟩
  dsimp only [U]
  rw [dif_pos hk]
  exact (h k hk i).choose_spec

def pathRows (U : QueryLists) (k i : ℕ) :=
  responseRow k (subRows k) (subCols k) i (U k i)

def pathFrom (U : QueryLists) (k : ℕ) : PathTest k :=
  outerTest (checkerSpace k) (lastSpace k) (pathRows U k)

theorem pathFrom_valid {U : QueryLists} (h : QueryValid U) (hk : 0 < k) :
    PathValid k (pathFrom U k) := by
  refine ⟨(outerTest_cost (T:=pathRows U k) (checkerSpace k) (lastSpace k)
    (fun j => responseRow_cost (h k hk j))).trans (checkerBudget k),?_⟩
  refine outerTest_sets (T:=pathRows U k) (checkerSpace k) (lastSpace k)
    (f:=responseRead (blocksOf hk)) (fun j => responseRow_sets (h k hk j)) ?_
  intro x
  rw [lastStep,lastRule_succ]
  exact responses_all (blocksOf hk) (blocks_covering hk) x

theorem uniform_pathFrom {U : QueryLists} (hu : QueryGenerated U) :
    PathMachine (fun k => k) (pathFrom U) :=
  uniform_outerTest (v:=checkScratch) (A:=pathRows U) labelBits_fast pathRoom_fast
    lastStep_fast checkerSpace lastSpace
    (uniform_responseRow (U:=indexed U) TMPair.unpair.fst
      (subRows_fast.comp TMPair.unpair.fst) (subCols_fast.comp TMPair.unpair.fst)
      TMPair.unpair.snd hu)

theorem pathFrom_reindex {U : QueryLists} (hu : QueryGenerated U) {s : ℕ → ℕ} (hs : Fast s) :
    PathMachine s (fun q => pathFrom U (s q)) :=
  uniform_reindex (uniform_pathFrom hu) hs

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Basis Route
section

/-! # Route either original word, including the conjugate representation -/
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

theorem pair_surj (k l : ℕ) (hg : g = 2^b) (hr : r = 2^t) :
    Function.Surjective (code (A:=PairWords k l g r)) := by
  suffices hb : Function.Bijective (code (A:=PairWords k l g r)) from hb.surjective
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun _ _ h => Encoding.inj h,?_⟩
  change Fintype.card (PairWords k l g r) = Fintype.card (Bits (pairBits k l g r))
  rw [pair_width]
  simp only [Bits,PairWords,Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,hg,hr,← pow_add,← pow_succ',Nat.clog_pow 2 _ (by decide)]
  rw [← pow_mul,mul_comm]

theorem paired_amplitude {d : ℕ} (U T : Haar.Mat d) (v : HaarPair.Joint k l d)
    (y : Word k d × Word l d) :
    HaarPair.changeLeft U (HaarPair.changeRight T v) y =
      ∑ x : Word k d × Word l d, (powerMatrix k U y.1 x.1 * powerMatrix l T y.2 x.2) * v x := by
  obtain ⟨a,b⟩ := y
  rw [OriginalAlphabet.left_apply,Fintype.sum_prod_type]
  simp only [OriginalAlphabet.right_apply,mul_sum,mul_assoc]

theorem paired_qubits (hg : g = 2^b) (hr : r = 2^t)
    (U T : Haar.Mat (2*(g*r))) (C D : Circuit (width (Letter g r)))
    (hC : ∀ x y : Letter g r, run C (ket (code x)) (code y) = U y x)
    (hD : ∀ x y : Letter g r, run D (ket (code x)) (code y) = T y x)
    (v : States k l g r) :
    run (pairedCircuit k l (2*(g*r)) C D) (jointData k l g r v) =
      jointData k l g r (HaarPair.paired U T v) := by
  apply PiLp.ext
  intro z
  obtain ⟨y,rfl⟩ := pair_surj k l hg hr z
  change run (pairedCircuit k l (2*(g*r)) C D)
    (∑ x, v.val x • ket (code x)) (code y) =
    wordRegister (PairWords k l g r) (HaarPair.changeLeft U (HaarPair.changeRight T v.val)) (code y)
  rw [wordRegister_at,paired_amplitude,map_sum,BinaryQFT.sum_at]
  apply sum_congr rfl
  intro x _
  rw [map_smul,PiLp.smul_apply,smul_eq_mul,pair_at U T _ _ hC hD]
  exact mul_comm _ _

def routeCircuit (k l : ℕ) (hg : g = 2^b) (hr : r = 2^t) (q : PulseChoice) :
    Circuit (pairBits k l g r) :=
  let C := letterCircuit hg hr q.2.1
  pairedCircuit k l (2*(g*r)) (if q.1 then [] else C) (if q.1 then C else [])

theorem idle_entry {d : ℕ} (x y : Fin d) :
    run ([] : Circuit (width (Fin d))) (ket (code x)) (code y) =
      (1 : Haar.Mat d) y x := by
  have hi : Function.Injective (code (A:=Fin d)) := fun _ _ h => Encoding.inj h
  change ket (code x) (code y) = _
  simp [ket,Matrix.one_apply,hi.eq_iff]

theorem route_physical (hg : g = 2^b) (hr : r = 2^t) (dual : Bool) (q : PulseChoice)
    (v : States k l g r) :
    run (routeCircuit k l hg hr q) (jointData k l g r v) =
      jointData k l g r (routeBasis k l (chosen r ⟨b,hg⟩ dual q) v) := by
  let p := chosen r ⟨b,hg⟩ dual q
  have hw : p.which = q.1 := rfl
  have hd : p.dual = dual := rfl
  unfold routeCircuit
  change _ = jointData k l g r (HaarPair.paired (if p.which then 1 else p.change.val)
    (if p.which then HaarPair.secondUnitary p.change p.dual else 1) v)
  rw [hw,hd]
  refine paired_qubits hg hr _ _ _ _ ?_ ?_ v
  · intro x y
    split
    · exact idle_entry x y
    · exact letter_chosen hg hr dual q x y
  intro x y
  split
  · rw [letter_chosen hg hr dual q]
    unfold HaarPair.secondUnitary p
    split
    · rw [Haar.bar_eq,chosen_real]
    · rfl
  · exact idle_entry x y

theorem undo_physical (hg : g = 2^b) (hr : r = 2^t) (dual : Bool) (q : PulseChoice)
    (v : States k l g r) :
    run (dagger (routeCircuit k l hg hr q))
      (jointData k l g r (routeBasis k l (chosen r ⟨b,hg⟩ dual q) v)) =
      jointData k l g r v := by
  rw [run_dagger,← route_physical hg hr dual q v,LinearIsometryEquiv.symm_apply_apply]

end FourierSchur.PulseGrid

end
end

-- Small Uniform Query Family
section

/-! # Wiring a shared lookup program through both path checks in each direction of the transform -/
set_option autoImplicit false
set_option maxHeartbeats 205000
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

abbrev LocalLists := ∀ q j,
  GrowthParts (level q j) (timeBits q) (stageBank q j) × Circuit (cellBank (level q j) (timeBits q))

def LocalValid (R : LocalLists) : Prop :=
  ∀ q j, GrowthValid (level_pos q j) (growth_fits (level q j) (timeBits q) (timeBits q))
    (R q j).1 ∧ CellReady (level q j) (timeBits q) (R q j).2

def LocalPrinted (R : LocalLists) : Prop :=
  PrintGrowth (fun z => level z.unpair.1 z.unpair.2) (fun z => timeBits z.unpair.1)
    (fun z => stageBank z.unpair.1 z.unpair.2) (fun z => (R z.unpair.1 z.unpair.2).1) ∧
  Uniform parameters (fun z => cellBank (level z.unpair.1 z.unpair.2) (timeBits z.unpair.1))
    (fun z => (R z.unpair.1 z.unpair.2).2)

theorem local_lists_exist : ∃ R, LocalValid R := by
  have hg (q j : ℕ) := growth_parts (n:=stageBank q j) (level_pos q j)
    (SmallDigits.addresses (level_lt q j) q.unpair.2)
    (growth_fits (level q j) (timeBits q) (timeBits q))
  have hc (q j : ℕ) := cell_exists (level q j) (timeBits q)
  exact ⟨fun q j => ((hg q j).choose,(hc q j).choose),
    fun q j => ⟨(hg q j).choose_spec,(hc q j).choose_spec⟩⟩

def withChecks (R : LocalLists) (U : QueryLists) : DataLists :=
  fun q j => ⟨(R q j).1,(R q j).2,pathFrom U (level q j),pathFrom U (level q j+1)⟩

theorem withChecks_valid {R : LocalLists} {U : QueryLists} (h : LocalValid R) (hu : QueryValid U) :
    DataValid (withChecks R U) :=
  fun q j => ⟨(h q j).1,(h q j).2,pathFrom_valid hu (level_pos q j),
    pathFrom_valid hu (Nat.succ_pos _)⟩

theorem withChecks_generated {R : LocalLists} {U : QueryLists} (h : LocalPrinted R)
    (hu : QueryGenerated U) : DataGenerated (withChecks R U) :=
  ⟨h.1,h.2,pathFrom_reindex hu level_fast,pathFrom_reindex hu (succ_fast.comp level_fast)⟩

def withQueries (R : LocalLists) (U : QueryLists) := machineLists (withChecks R U)

theorem physical_queries : ∃ R U, LocalValid R ∧ QueryValid U ∧
    Correct (withQueries R U) ∧ Bounds (withQueries R U) := by
  obtain ⟨R,h⟩ := local_lists_exist
  obtain ⟨U,hu⟩ := queries_exist
  have hc := built_correct (runInputs_valid (routed_valid (withChecks_valid h hu)))
  exact ⟨R,U,h,hu,hc,bounds hc⟩

theorem printed_queries {R : LocalLists} {U : QueryLists} (h : LocalValid R) (hu : QueryValid U)
    (hp : LocalPrinted R) (hq : QueryGenerated U) :
    Uniform parameters work (assemble (withQueries R U)) ∧
    Uniform parameters work (fun q => dagger (assemble (withQueries R U) q)) ∧
    Bounds (withQueries R U) :=
  generated_lists (withChecks_valid h hu) (withChecks_generated hp hq)

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Basis Inverse
section

/-! # Exact inverse on arbitrary data, and the forward and reverse gate counts -/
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

open scoped InnerProductSpace
open HaarFinalParam
variable {K p c D L : ℕ} {a A : ℝ}

theorem adjoint_right {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] (U : E →L[ℂ] E)
    (hU : ∀ v w : E, ⟪U v,U w⟫_ℂ = ⟪v,w⟫_ℂ) (x : E) :
    U (ContinuousLinearMap.adjoint U x) = x := by
  have hi (v : E) : ContinuousLinearMap.adjoint U (U v) = v :=
    DFunLike.congr_fun (U.inner_map_map_iff_adjoint_comp_self.mp hU) v
  have hs : Function.Surjective U :=
    LinearMap.surjective_of_injective (f:=U.toLinearMap) (Function.LeftInverse.injective hi)
  obtain ⟨y,rfl⟩ := hs x
  rw [hi]

def backBasis (k l : ℕ) (p : Pulse g r) :=
  ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=States k l g r) (F:=States k l g r) (routeBasis k l p)

theorem route_back (p : Pulse g r) (v : States k l g r) :
    routeBasis k l p (backBasis k l p v) = v := by
  have h := adjoint_right (E:=States k l g r) (routeBasis k l p) (routeBasis_inner p) v
  exact h

theorem unroute_physical (hg : g = 2^b) (hr : r = 2^t) (dual : Bool) (q : PulseChoice)
    (v : States k l g r) :
    run (dagger (routeCircuit k l hg hr q)) (jointData k l g r v) =
      jointData k l g r (backBasis k l (chosen r ⟨b,hg⟩ dual q) v) := by
  have h := undo_physical hg hr dual q (backBasis k l (chosen r ⟨b,hg⟩ dual q) v)
  rw [route_back] at h
  exact h

def wordChange (k l : ℕ) (hg : g = 2^b) (hr : r = 2^t) (q : PulseChoice) (undo : Bool) :=
  if undo then dagger (routeCircuit k l hg hr q) else routeCircuit k l hg hr q

def wordAction (k l : ℕ) (p : Pulse g r) (undo : Bool) :=
  if undo then backBasis k l p else routeBasis k l p

theorem change_physical (hg : g = 2^b) (hr : r = 2^t) (dual : Bool) (q : PulseChoice)
    (undo : Bool) (v : States k l g r) :
    run (wordChange k l hg hr q undo) (jointData k l g r v) =
      jointData k l g r (wordAction k l (chosen r ⟨b,hg⟩ dual q) undo v) := by
  cases undo
  · exact route_physical hg hr dual q v
  · exact unroute_physical hg hr dual q v

theorem route_length (k l : ℕ) (hg : g = 2^b) (hr : r = 2^t) (q : PulseChoice) :
    (routeCircuit k l hg hr q).length =
      (if q.1 then l else k) * (if q.2.1 then b else 1) := by
  simp only [routeCircuit,pair_length]
  split <;> simp [letter_length]

theorem word_length (k l : ℕ) (hg : g = 2^b) (hr : r = 2^t) (q : PulseChoice) (undo : Bool) :
    (wordChange k l hg hr q undo).length =
      (if q.1 then l else k) * (if q.2.1 then b else 1) := by
  unfold wordChange
  split <;> simp only [dagger_cost,route_length]

theorem pulse_word_price (hg : g = Moments.groupCount K p) (hr : r = Moments.groupSize K p)
    (hk : k ≤ K) (hl : l ≤ K) (q : PulseChoice) (undo : Bool) :
    (wordChange k l (b:=p - Moments.groupBits K p) (t:=Moments.groupBits K p)
      hg hr q undo).length ≤ K * (p+1) := by
  refine (word_length k l (b:=p-Moments.groupBits K p) (t:=Moments.groupBits K p)
    hg hr q undo).trans_le ?_
  exact Nat.mul_le_mul (by split <;> assumption) (by split <;> omega)

theorem physical_price (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hA : 0 < A) (hD : (D:ℝ) ≤ Real.exp (a*L)) (hk : k ≤ K) (hl : l ≤ K) (q : PulseChoice) :
    let C := routeCircuit k l (b:=bits L c D - Moments.groupBits K (bits L c D))
      (t:=Moments.groupBits K (bits L c D)) hg hr q
    ((C.length + (dagger C).length : ℕ):ℝ) ≤ 2 * K * clockFactor a A c * L := by
  intro C
  have hc : C.length ≤ K * (bits L c D+1) := pulse_word_price hg hr hk hl q false
  have hh := padded_clock hL ha hA hD
  have he : ((bits L c D + 1 : ℕ):ℝ) ≤ clockFactor a A c * L :=
    (Nat.cast_le.mpr (by omega : bits L c D + 1 ≤ clockDepth a A L c + 3)).trans (clock_upper hL ha hA)
  rw [dagger_cost,← two_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc ((2:ℝ)*K),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (Nat.cast_le.mpr hc).trans (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left he (by positivity))

end FourierSchur.PulseGrid

end
end
