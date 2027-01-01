import Reference.ExteriorPowers.ExteriorCompressOrder
import Reference.PulseCircuits.WireSides
import Reference.PulseCircuits.MaskWidth
import Reference.PulseGeneration.MatrixOutside

-- Exterior Dual Row
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reverse-ordered exterior creators act on test functions. The row
identity below is valid also on repeated words and arbitrary spectators. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open Transfer (Test create remove unitOp signAt)
variable {m d : ℕ}

noncomputable def actRow : {m : ℕ} → (Fin m → Fin d) → Test d → Test d
  | 0, _, f => f
  | m+1, a, f => actRow (fun i : Fin m => a i.succ) (create (a 0) f)

theorem act_succ (a : Fin (m+1) → Fin d) (f : Test d) :
    actRow a f = actRow (fun i : Fin m => a i.succ) (create (a 0) f) := by sorry

theorem act_add (a : Fin m → Fin d) (f g : Test d) :
    actRow a (f+g) = actRow a f + actRow a g := by sorry

theorem act_zero (a : Fin m → Fin d) : actRow a 0 = 0 := by sorry

theorem act_neg (a : Fin m → Fin d) (f : Test d) : actRow a (-f) = -actRow a f := by sorry

theorem act_update_zero (a : Fin (m+1) → Fin d) (u : Fin d) (f : Test d) :
    actRow (Function.update a 0 u) f =
      actRow (fun i : Fin m => a i.succ) (create u f) := by sorry

theorem act_update_succ (a : Fin (m+1) → Fin d) (u : Fin d) (f : Test d) (j : Fin m) :
    actRow (Function.update a j.succ u) f =
      actRow (Function.update (fun i : Fin m => a i.succ) j u) (create (a 0) f) := by sorry

theorem act_intertwining (a : Fin m → Fin d) (u v : Fin d) (f : Test d) :
    actRow a (unitOp u v f) = unitOp u v (actRow a f) +
      ∑ j : Fin m, if a j = v then actRow (Function.update a j u) f else 0 := by sorry

theorem act_empty (a : Fin m → Fin d) (u v : Fin d) (f : Test d) :
    actRow a (unitOp u v f) ∅ =
      ∑ j : Fin m, if a j = v then actRow (Function.update a j u) f ∅ else 0 := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Mask
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Active prefix masks and the physical word ordering for the swap calls of Appendix I. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.ExteriorMask
open Tableaux Model QueryPhysical
open scoped Classical
variable {p k l K b : ℕ}

def extend (K : ℕ) (hb : 0 < b) (w : Word k b) : Word K b :=
  fun i => if hi : i.val < k then w ⟨i.val,hi⟩ else ⟨0,hb⟩

def mask (K k : ℕ) : Bits K := fun i => decide (i.val < k)

def ctrl (K k l : ℕ) (q : ElementaryFixed.W p) : Controls p K :=
  (q,false,mask K k,mask K l)

def double (K : ℕ) (hb : 0 < b) (w : Word k b) (z : Word l b) : Word (K+K) b :=
  Fin.append (extend K hb w) (extend K hb z)

end FourierSchur.ExteriorMask

end
end

-- Exterior Dual Adjoint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Adjoints of exterior creation and deletion, including the spectator copies.
A toggle is a bijection on the full bitmap basis, even outside middle degree. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open Transfer (signAt copyUnit)
open scoped ComplexConjugate

def toggle (t : Fin r) (u : Modes r) (x : Group r) : Group r :=
  Function.update x t (if u ∈ x t then (x t).erase u else insert u (x t))

theorem toggle_twice (t : Fin r) (u : Modes r) : Function.Involutive (toggle t u) := by sorry

def createAt (t : Fin r) (u : Modes r) (f : Group r → ℂ) (x : Group r) : ℂ :=
  if u ∈ x t then 0 else signAt u (x t) * f (toggle t u x)

def removeAt (t : Fin r) (u : Modes r) (f : Group r → ℂ) (x : Group r) : ℂ :=
  if u ∈ x t then signAt u (x t) * f (toggle t u x) else 0

theorem copy_decompose (t : Fin r) (u v : Modes r) (f : Group r → ℂ) :
    copyUnit t u v f = removeAt t v (createAt t u f) := by sorry

theorem remove_adjoint (t : Fin r) (u : Modes r) (f g : Group r → ℂ) :
    ∑ x, conj (removeAt t u f x) * g x =
      ∑ x, conj (f x) * createAt t u g x := by sorry

theorem create_adjoint (t : Fin r) (u : Modes r) (f g : Group r → ℂ) :
    ∑ x, conj (createAt t u f x) * g x =
      ∑ x, conj (f x) * removeAt t u g x := by sorry

theorem copy_adjoint (t : Fin r) (u v : Modes r) (f g : Group r → ℂ) :
    ∑ x, conj (copyUnit t u v f x) * g x =
      ∑ x, conj (f x) * copyUnit t v u g x := by sorry

theorem collective_adjoint (u v : Modes r) (f g : Group r → ℂ) :
    ∑ x, conj (collective u v f x) * g x =
      ∑ x, conj (f x) * collective v u g x := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Link
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exact bit circuit implements the adjoint of the pullback on amplitudes.
The auxiliary system may be entangled with all letters of the data. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

theorem scale_sq (x : Group r) : scale x * scale x = 1 := by sorry

def complementOrder (r : ℕ) : Equiv.Perm (Group r) :=
  ⟨opposite,opposite,opposite_twice,opposite_twice⟩

theorem transform_value (f : Vector k r) (w : Letters k r) (x : Group r) :
    transform k r f (w,x) = scale x * f (w,opposite x) := by sorry

def slice (f : Vector k r) (w : Letters k r) : Space (cells r) :=
  ∑ x, f (w,x) • ket (occupancy x)

theorem slice_scale (f : Vector k r) (w : Letters k r) (c : ℂ) :
    slice (c • f) w = c • slice f w := by sorry

theorem slice_norm (f : Vector k r) (w : Letters k r) :
    ‖slice f w‖^2 = ∑ x : Group r, ‖f (w,x)‖^2 := by sorry

theorem slice_forward (f : Vector k r) (w : Letters k r) :
    run (complement (cells r)) (slice (transform k r f) w) = slice f w := by sorry

theorem slice_reverse (f : Vector k r) (w : Letters k r) :
    run (dagger (complement (cells r))) (slice f w) = slice (transform k r f) w := by sorry

theorem transform_isometry (f : Vector k r) : ‖transform k r f‖ = ‖f‖ := by sorry

theorem pulse_group (hr : 0 < r) (t : ℝ) (f : Vector k r) (w : Letters k r) :
    slice (pulse k r true t (transform k r f)) w =
      run (dagger (complement (cells r)))
        (Complex.exp (Complex.I * (t:ℂ) * k) • slice (pulse k r false t f) w) := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Compress Hodge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The signed complement on physical alternating tensor words, with clean reverse expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.ExteriorCompress
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (ket join)
open SmallValid (bits)
open scoped Classical
variable {n d m z a b : ℕ} {v : ℕ → Bool} {X Y : DataBank}

open ExteriorDual (Rows Orders sortedRows permRows middle occupancy cells orderAmplitude)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.ClockLift
open OriginalAlphabet.RowMove (tagged_ket)
open SmallCycleControl (tagged)
open PulseRoutePlace (transport transport_ket relabel run_relabel relabel_length liftWires transport_clean)
open OriginalAlphabet.PulseAddress
open GridTensorCore (read read_at state state_at)
open NandCompiler (zeros clean_ket)
variable {r p : ℕ}

open ExteriorDual (opposite middle_opposite scale complement)
open TMAdjoint (uniform_append uniform_dagger)

def holes (r : ℕ) : Circuit (total r) :=
  widen (Nat.le_add_right (r*col r+cells r) (r*work r))
    (SchurControl.carry (r*col r) (complement (cells r)))

theorem holes_run (σ : Orders r) (x : ExteriorDual.Group r) :
    run (holes r) (packedState σ x) = scale x • packedState σ (opposite x) := by sorry

theorem holes_group (x : ExteriorDual.Group r) :
    run (holes r) (compressed x) = scale x • compressed (opposite x) := by sorry

def hodge (hr : 0<r) := bundle hr ++ holes r ++ dagger (bundle hr)

theorem hodge_run (hr : 0<r) (x : ExteriorDual.Group r) (h : middle x) :
    run (hodge hr) (alternating x h) = scale x • alternating (opposite x) (middle_opposite h) := by sorry

theorem hodge_reverse (hr : 0<r) (x : ExteriorDual.Group r) (h : middle x) :
    run (dagger (hodge hr)) (scale x • alternating (opposite x) (middle_opposite h)) =
      alternating x h := by sorry

theorem hodge_superposition {I : Type} [Fintype I] (hr : 0<r)
    (x : I → ExteriorDual.Group r) (h : ∀ i, middle (x i)) (a : I → ℂ) :
    run (hodge hr) (∑ i, a i • alternating (x i) (h i)) =
      ∑ i, (a i * scale (x i)) • alternating (opposite (x i)) (middle_opposite (h i)) := by sorry

theorem hodge_print {f : ℕ → ℕ} (hf : Fast f) (hr : ∀ q, 0<f q) :
    Uniform parameters (fun q => total (f q)) (fun q => hodge (hr q)) ∧
    Uniform parameters (fun q => total (f q)) (fun q => dagger (hodge (hr q))) := by sorry

theorem hodge_fee (hr : 0<r) : (hodge hr).length ≤ 2 * (r * (12 * perRow r)) + 6*r^2 := by sorry

end FourierSchur.ExteriorCompress

end
end

-- Exterior Dual Row Range
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Amplitudes are sampled at the occupied subset. On an increasing row
there is no sign, since the largest entry is inserted first. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open Transfer (Test create remove unitOp signAt)
variable {m d : ℕ}

def entries (a : Fin m → Fin d) : Finset (Fin d) := Finset.univ.image a

theorem entries_succ (a : Fin (m+1) → Fin d) :
    entries a = insert (a 0) (entries fun i : Fin m => a i.succ) := by sorry

theorem act_entries (a : Fin m → Fin d) (f : Test d) (I : Finset (Fin d)) :
    actRow a f I = actRow a 1 I * f (entries a ∪ I) := by sorry

theorem act_read (a : Fin m → Fin d) (f : Test d) :
    actRow a f ∅ = actRow a 1 ∅ * f (entries a) := by sorry

theorem act_sorted (a : Fin m → Fin d) (ha : StrictMono a) (f : Test d) :
    actRow a f ∅ = f (entries a) := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Mask Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both site lists enumerate their active letters in increasing order, with the second shifted by K. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.ExteriorMask
open Tableaux SiteWidth PulseSlot.Masked QueryPhysical
open HaarPair (Joint)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {p k l K b n D : ℕ} {s t : Finset (Fin n)}

def one (hk : k ≤ K) (i : Fin k) : Fin (K+K) := Fin.castAdd K (Fin.castLE hk i)
def two (hl : l ≤ K) (i : Fin l) : Fin (K+K) := Fin.natAdd K (Fin.castLE hl i)

theorem one_strict (hk : k ≤ K) : StrictMono (one hk) := by sorry

theorem two_strict (hl : l ≤ K) : StrictMono (two hl) := by sorry

theorem left_sites (hk : k ≤ K) (l : ℕ) (q : ElementaryFixed.W p) :
    left (ctrl K k l q) = Finset.univ.image (one hk) := by sorry

theorem right_sites (k : ℕ) (hl : l ≤ K) (q : ElementaryFixed.W p) :
    right (ctrl K k l q) = Finset.univ.image (two hl) := by sorry

theorem left_size (hk : k ≤ K) (l : ℕ) (q : ElementaryFixed.W p) :
    (left (ctrl K k l q)).card = k := by sorry

theorem right_size (k : ℕ) (hl : l ≤ K) (q : ElementaryFixed.W p) :
    (right (ctrl K k l q)).card = l := by sorry

theorem read_sites (h : s.card = k) (f : Fin k → Fin n) (hf : StrictMono f)
    (hs : s = Finset.univ.image f) (w : Word n b) (i : Fin s.card) :
    (wordEquiv s w).2 i = w (f (Fin.cast h i)) := by sorry

end FourierSchur.ExteriorMask

end
end

-- Exterior Mask Slice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The spectator register is fixed, including when either of the active words is empty. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.ExteriorMask
open Tableaux SiteWidth PulseSlot.Masked QueryPhysical
open HaarPair (Joint)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {p k l K b n D : ℕ} {s t : Finset (Fin n)}

def store (s t : Finset (Fin n)) (z : Rest s t b) (x : Joint s.card t.card b) :
    Register n b :=
  WithLp.toLp 2 fun w => if (extract s t w).1 = z then x (extract s t w).2 else 0

theorem read_store (h : Disjoint s t) (z y : Rest s t b) (x : Joint s.card t.card b) :
    slice s t y (store s t z x) = if y = z then x else 0 := by sorry

theorem store_norm (h : Disjoint s t) (z : Rest s t b) (x : Joint s.card t.card b) :
    ‖store s t z x‖ = ‖x‖ := by sorry

theorem by_slice (s t : Finset (Fin n)) {u v : Register n b}
    (h : ∀ y : Rest s t b, slice s t y u = slice s t y v) : u = v := by sorry

theorem store_action (h : Disjoint s t) (z : Rest s t b)
    (x : HaarPair.Space s.card t.card b D) (dual : Bool) (τ : ℝ) :
    QueryPrecision.evolution (QueryPrecision.interaction b s t dual) D τ (store s t z x.val) =
    store s t z (OriginalAlphabet.Retained.evolution s.card t.card b D dual τ x).val := by sorry

end FourierSchur.ExteriorMask

end
end

-- Exterior Dual Unitary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Self-adjointness on the whole joint space.  In a row of the swap the
auxiliary is read at the replaced data letter.  Exchanging that letter
with the free summation index turns the row into its adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open scoped ComplexConjugate
def exchange (i : Fin k) (z : Letters k r × Modes r) :
    Letters k r × Modes r := (Function.update z.1 i z.2,z.1 i)

theorem exchange_twice (i : Fin k) : Function.Involutive (exchange (r:=r) i) := by sorry

theorem exchange_sum (i : Fin k) (F : Letters k r → Modes r → ℂ) :
    ∑ w, ∑ u, F (Function.update w i u) (w i) = ∑ w, ∑ u, F w u := by sorry

theorem data_adjoint (i : Fin k) (f g : Joint k r) :
    ∑ w, ∑ u, ∑ x, conj (collective (w i) u (f (Function.update w i u)) x) * g w x =
      ∑ w, ∑ u, ∑ x, conj (f w x) * collective (w i) u (g (Function.update w i u)) x := by sorry

theorem lanes_adjoint (f g : Joint k r) :
    ∑ w, ∑ x, conj (lanes false f w x) * g w x =
      ∑ w, ∑ x, conj (f w x) * lanes false g w x := by sorry

theorem H_symmetric (k r : ℕ) : IsSelfAdjoint (H k r false) := by sorry

theorem pulse_unitary (k r : ℕ) (t : ℝ) : pulse k r false t ∈ unitary (Operator k r) := by sorry

theorem pulse_norm (t : ℝ) (f : Vector k r) : ‖pulse k r false t f‖ = ‖f‖ := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Boundary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Encoding on the two sides of the positive-swap pulse. The clock and
the unary data flags are retained. These identities hold on every data
coefficient of an arbitrary joint vector. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open GridFlagAux (turn)
open PulseCompact (beside)

abbrev room (p n r : ℕ) := 2*p+4+n+cells r

def before (p n r : ℕ) : Circuit (room p n r) :=
  beside (2*p+4+n) (complement (cells r))

def correctionBank (p n r : ℕ) : Circuit (room p n r) :=
  place (flat (2*p+4+n) (cells r)) (flags p n)

def after (p n r : ℕ) : Circuit (room p n r) :=
  correctionBank p n r ++ beside (2*p+4+n) (dagger (complement (cells r)))

def encoded (t : Bits (2*p+4)) (x : Bits n) (f : Vector k r) (w : Letters k r) :
    Space (room p n r) :=
  slot (turn (flat (2*p+4+n) (cells r))) (join t x) (slice f w)

theorem before_run (t : Bits (2*p+4)) (x : Bits n) (f : Vector k r) (w : Letters k r) :
    run (before p n r) (encoded t x (transform k r f) w) = encoded t x f w := by sorry

theorem phase_slot (t : Bits (2*p+4)) (x : Bits n) (v : Space (cells r)) :
    run (correctionBank p n r) (slot (turn (flat (2*p+4+n) (cells r))) (join t x) v) =
      correction (occupiedCount x) (decode p t) •
        slot (turn (flat (2*p+4+n) (cells r))) (join t x) v := by sorry

theorem after_run (hr : 0 < r) (t : Bits (2*p+4)) (x : Bits n) (hx : occupiedCount x = k)
    (f : Vector k r) (w : Letters k r) :
    run (after p n r) (encoded t x (pulse k r false (decode p t) f) w) =
      encoded t x (pulse k r true (decode p t) (transform k r f)) w := by sorry

theorem after_distance (hr : 0 < r) (t : Bits (2*p+4)) (x : Bits n) (hx : occupiedCount x = k)
    (f : Vector k r) (w : Letters k r) (v : Space (room p n r)) :
    ‖run (after p n r) v - encoded t x (pulse k r true (decode p t) (transform k r f)) w‖ =
      ‖v - encoded t x (pulse k r false (decode p t) f) w‖ := by sorry

theorem bill (p n r : ℕ) :
    (before p n r).length + (after p n r).length ≤ 12*r^2 + n*(p+3) := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Compress Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit linear times cubic-logarithmic bounds per row, including uncomputation. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.ExteriorCompress
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (ket join)
open SmallValid (bits)
open scoped Classical
variable {n d m z a b : ℕ} {v : ℕ → Bool} {X Y : DataBank}

open ExteriorDual (Rows Orders sortedRows permRows middle occupancy cells orderAmplitude)
open OriginalAlphabet.Hot (rows)

open OriginalAlphabet.RowMove (tagged_ket)
open SmallCycleControl (tagged)
open PulseRoutePlace (transport transport_ket relabel run_relabel relabel_length liftWires transport_clean)
open OriginalAlphabet.PulseAddress
open GridTensorCore (read read_at state state_at)
open NandCompiler (zeros clean_ket)
variable {r p : ℕ}

def level (r : ℕ) := wideBits r (r+r)+1

theorem level_le (h : m ≤ r+(r+r)+1) : bits m ≤ level r := by sorry

theorem stable_limit (_hr : 0 < r) (hm : 0<m) (hu : m ≤ 3*r)
    (ha : a ≤ 2*level r) (hb : b ≤ 2*level r) :
    stableCost m a b ≤ 2 + 420 * r * level r ^ 3 := by sorry

theorem room_limit (hr : 0<r) :
    perRow r ≤ 2000 * r * level r ^ 3 := by sorry

theorem total_limit (hr : 0<r) : total r ≤ 2000 * r^2 * level r^3 := by sorry

theorem hodge_limit (hr : 0<r) : (hodge hr).length ≤ 50000 * r^2 * level r^3 := by sorry

end FourierSchur.ExteriorCompress

end
end

-- Exterior Dual Row Sign
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exterior signs agree with physical permutation signs in a row. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open Transfer (Test create remove unitOp signAt)
variable {m d : ℕ}

open Equiv (swap)

theorem swap_succ (i j a : Fin m) :
    swap i.succ j.succ a.succ = (swap i j a).succ := by sorry

theorem act_front (a : Fin (m+2) → Fin d) (f : Test d) :
    actRow (a ∘ swap 0 (Fin.succ 0)) f = -(actRow a f) := by sorry

theorem act_adjacent (a : Fin (m+1) → Fin d) (f : Test d) (i : Fin m) :
    actRow (a ∘ swap i.castSucc i.succ) f = -(actRow a f) := by sorry

theorem rowSign_mul (σ τ : Equiv.Perm (Fin m)) :
    rowSign (σ*τ) = rowSign σ * rowSign τ := by sorry

theorem rowSign_reverse (σ : Equiv.Perm (Fin m)) : rowSign σ.symm = rowSign σ := by sorry

theorem act_perm (σ : Equiv.Perm (Fin m)) (f : Test d) (I : Finset (Fin d)) :
    ∀ a : Fin m → Fin d, actRow (a ∘ σ) f I = rowSign σ * actRow a f I := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Mask Padding
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Canonical zero-filled spectator assignments give the padded word in its physical order. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.ExteriorMask
open Tableaux SiteWidth PulseSlot.Masked QueryPhysical
open HaarPair (Joint)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {p k l K b n D : ℕ} {s t : Finset (Fin n)}

def blank (s t : Finset (Fin n)) (hb : 0 < b) : Rest s t b := fun _ => ⟨0,hb⟩

theorem blank_outside (hb : 0 < b) (q : ElementaryFixed.W p) (x : Word k b) (y : Word l b)
    (i : Fin (K+K))
    (hi : i ∉ left (ctrl K k l q) ∪ right (ctrl K k l q)) : double K hb x y i = ⟨0,hb⟩ := by sorry

theorem read_double (hk : k ≤ K) (hl : l ≤ K) (hb : 0 < b) (q : ElementaryFixed.W p)
    (x : Word k b) (y : Word l b) :
    extract (left (ctrl K k l q)) (right (ctrl K k l q)) (double K hb x y) =
      (blank _ _ hb, x ∘ Fin.cast (left_size hk l q), y ∘ Fin.cast (right_size k hl q)) := by sorry

theorem merge_double (hk : k ≤ K) (hl : l ≤ K) (hb : 0 < b) (q : ElementaryFixed.W p)
    (x : Word k b) (y : Word l b) :
    merge (left (ctrl K k l q)) (right (ctrl K k l q)) (blank _ _ hb)
      (x ∘ Fin.cast (left_size hk l q)) (y ∘ Fin.cast (right_size k hl q)) =
    double K hb x y := by sorry

end FourierSchur.ExteriorMask

end
end

-- Exterior Mask Width
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All assignments outside one active word occur as a fixed spectator and a word in the other mask. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.ExteriorMask
open Tableaux SiteWidth PulseSlot.Masked QueryPhysical
open HaarPair (Joint)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {p k l K b n D : ℕ} {s t : Finset (Fin n)}

theorem other_covers (s t : Finset (Fin n)) (hb : 0 < b) (u : Outside s b) :
    ∃ (z : Rest s t b) (y : Word t.card b), other s t z y = u := by sorry

theorem joint_fits (h : Disjoint s t) (hb : 0 < b) (v : Register n b)
    (hv : ∀ z, slice s t z v ∈ HaarPair.space s.card t.card b D) :
    fits D s v ∧ fits D t v := by sorry

theorem store_fits (h : Disjoint s t) (hb : 0 < b) (z : Rest s t b)
    (x : HaarPair.Space s.card t.card b D) :
    fits D s (store s t z x.val) ∧ fits D t (store s t z x.val) := by sorry

end FourierSchur.ExteriorMask

end
end

-- Exterior Compress Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! No permutation ancilla is needed on input. The initial words occupy the contiguous prefix,
with one little-endian code per letter and all remaining wires at zero. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.ExteriorCompress
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (ket join)
open SmallValid (bits)
open scoped Classical
variable {n d m z a b : ℕ} {v : ℕ → Bool} {X Y : DataBank}

open ExteriorDual (Rows Orders sortedRows permRows middle occupancy cells orderAmplitude)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.ClockLift
open OriginalAlphabet.RowMove (tagged_ket)
open SmallCycleControl (tagged)
open PulseRoutePlace (transport transport_ket relabel run_relabel relabel_length liftWires transport_clean)
open OriginalAlphabet.PulseAddress
open GridTensorCore (read read_at state state_at)
open NandCompiler (zeros clean_ket)
variable {r p : ℕ}

def words (w : Rows r) : Bits (r*col r) :=
  (read (rows r (col r))).symm (fun i => letters (w i))

def front (w : Rows r) : Bits (r*dst r (r+r)) :=
  (read (rows r (dst r (r+r)))).symm
    (fun i => join (read (rows r (col r)) (words w) i)
      (read (rows r (r+r)) (zeros (cells r)) i))

theorem extend_word {a b M : ℕ} (h : a+b ≤ M) (w : Bits a) :
    ReachPad ((Nat.le_add_right a b).trans h) (ket w) =
    ReachPad h (ket (join w (zeros b))) := by sorry

theorem words_read (w : Rows r) (i : Fin r) :
    read (rows r (col r)) (words w) i = letters (w i) := by sorry

theorem front_row (w : Rows r) (i : Fin r) :
    ReachPad (source_le r (r+r)) (ket (letters (w i))) =
    ReachPad (target_le r (r+r)) (ket (read (rows r (dst r (r+r))) (front w) i)) := by sorry

theorem clean_word (w : Rows r) :
    wordState w =
    ReachPad ((Nat.le_add_right (r*col r) (cells r)).trans
      (Nat.le_add_right (r*col r+cells r) (r*work r))) (ket (words w)) := by sorry

theorem letters_bit (w : Row n d) (i : Fin n) (j : Fin (SmallValid.bits d)) :
    letters w (finProdFinEquiv (i,j)) = BitCircuit.code (w i) j := by sorry

theorem words_bit (w : Rows r) (i j : Fin r) (k : Fin (SmallValid.bits (r+r))) :
    words w (finProdFinEquiv (i,finProdFinEquiv (j,k))) = BitCircuit.code (w i j) k := by sorry

end FourierSchur.ExteriorCompress

end
end

-- Exterior Dual Expanded
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The alternating embedding sampled on concrete words. Its coefficients
vanish for collisions, with canonical normalized weights otherwise. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open Transfer (Test create remove unitOp signAt)
variable {m d : ℕ}

open Equiv (swap)

theorem act_collision (a : Fin m → Fin d) (h : ¬Function.Injective a) (f : Test d)
    (I : Finset (Fin d)) : actRow a f I = 0 := by sorry

def shape (W : Rows r) : Group r := fun i => entries (W i)
def rowAmplitude (a : Fin r → Modes r) := rowScale r * actRow a 1 ∅
def rowProduct (W : Rows r) := ∏ i, rowAmplitude (W i)
def expandRows (f : Group r → ℂ) (W : Rows r) := rowProduct W * f (shape W)

theorem sorted_entries (x : Group r) (h : middle x) (i : Fin r) :
    entries (sortedRows x h i) = x i := by sorry

theorem perm_shape (x : Group r) (h : middle x) (σ : Orders r) :
    shape (permRows x h σ) = x := by sorry

theorem perm_factor (x : Group r) (h : middle x) (σ : Orders r) :
    rowProduct (permRows x h σ) = orderAmplitude σ := by sorry

theorem expand_perm (x : Group r) (h : middle x) (σ : Orders r) (f : Group r → ℂ) :
    expandRows f (permRows x h σ) = orderAmplitude σ * f x := by sorry

theorem expand_collision (f : Group r → ℂ) (W : Rows r) (i : Fin r)
    (hi : ¬Function.Injective (W i)) : expandRows f W = 0 := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Mask Sector
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The native state of one retained sector has exactly the prescribed ket expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.ExteriorMask
open Tableaux SiteWidth PulseSlot.Masked QueryPhysical
open HaarPair (Joint)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {p k l K b n D : ℕ} {s t : Finset (Fin n)}

open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState native_norm)
open NandCompiler (ket)

def sector (c : Controls p K) (u : Words K b) : Sections p K b :=
  fun d => if d = c then u else 0

theorem sector_support (c : Controls p K) (u : Words K b) :
    ∀ d, sector c u d ≠ 0 → d = c := by sorry

theorem sector_norm (c : Controls p K) (u : Words K b) :
    ‖nativeState (sector c u)‖ = ‖u‖ := by sorry

theorem sector_pulse (D : ℕ) (T : Controls p K → ℝ) (c : Controls p K) (u : Words K b) :
    pulse D T (sector c u) = sector c
      (QueryPrecision.evolution (QueryPrecision.interaction b (left c) (right c) c.2.1) D
        (T c) u) := by sorry

theorem sector_state (c : Controls p K) (u : Words K b) :
    nativeState (sector c u) = ∑ w, u w • ket (nativeCode c w) := by sorry

theorem store_state (c : Controls p K) (h : Disjoint s t)
    (z : Rest s t b) (x : Joint s.card t.card b) (e : Word n b → Word (K+K) b) :
    (∑ w, store s t z x w • ket (nativeCode c (e w))) =
    ∑ i : Word s.card b × Word t.card b, x i • ket (nativeCode c (e (merge s t z i.1 i.2))) := by sorry

end FourierSchur.ExteriorMask

end
end

-- Exterior Compress Canonical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Restore the exterior orientation as a physical phase, including when the list is controlled. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.ExteriorCompress
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (ket join)
open SmallValid (bits)
open scoped Classical
variable {n d m z a b : ℕ} {v : ℕ → Bool} {X Y : DataBank}

open ExteriorDual (Rows Orders sortedRows permRows middle occupancy cells orderAmplitude)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.ClockLift
open OriginalAlphabet.RowMove (tagged_ket)
open SmallCycleControl (tagged)
open PulseRoutePlace (transport transport_ket relabel run_relabel relabel_length liftWires transport_clean)
open OriginalAlphabet.PulseAddress
open GridTensorCore (read read_at state state_at)
open NandCompiler (zeros clean_ket)
variable {r p : ℕ}

open ExteriorDual (orientation shuffleSign opposite middle_opposite signRow signRow_run)
open TMAdjoint (uniform_append uniform_dagger)

def parityWire (hr : 0<r) : Fin (total r) :=
  ⟨(r.choose 2*r)%2,by
    have h : 2 ≤ cells r :=
      (show 2 ≤ r+r by omega).trans (Nat.le_mul_of_pos_left _ hr)
    unfold total
    omega⟩

def offset (i : Fin n) := signRow i ++ [bitNot i] ++ signRow i ++ [bitNot i]

theorem offset_ket (i : Fin n) (b : Bits n) :
    run (offset i) (ket b) = (-1:ℂ)^i.val • ket b := by sorry

theorem offset_run (i : Fin n) (x : Space n) :
    run (offset i) x = (-1:ℂ)^i.val • x := by sorry

theorem wire_sign (hr : 0<r) : (-1:ℂ)^(parityWire hr).val = orientation r := by sorry

def canonical (hr : 0<r) := hodge hr ++ offset (parityWire hr)

theorem canonical_run (hr : 0<r) (x : ExteriorDual.Group r) (h : middle x) :
    run (canonical hr) (alternating x h) =
      shuffleSign x • alternating (opposite x) (middle_opposite h) := by sorry

theorem canonical_reverse (hr : 0<r) (x : ExteriorDual.Group r) (h : middle x) :
    run (dagger (canonical hr))
      (shuffleSign x • alternating (opposite x) (middle_opposite h)) = alternating x h := by sorry

theorem canonical_print {f : ℕ → ℕ} (hf : Fast f) (hr : ∀ q, 0<f q) :
    Uniform parameters (fun q => total (f q)) (fun q => canonical (hr q)) ∧
    Uniform parameters (fun q => total (f q)) (fun q => dagger (canonical (hr q))) := by sorry

theorem canonical_limit (hr : 0<r) :
    (canonical hr).length ≤ 50000 * r^2 * level r^3 + 6 := by sorry

end FourierSchur.ExteriorCompress

end
end

-- Exterior Dual Sites
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exterior matrix unit is the sum of the physical matrix units
over a row.  All other rows may be in arbitrary joint superposition. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open Transfer (Test create remove unitOp signAt)
variable {m d : ℕ}

def rest (W : Rows r) (i : Fin r) : ℂ :=
  (∏ j ∈ Finset.univ.erase i, rowAmplitude (W j)) * rowScale r

def replace (W : Rows r) (i j : Fin r) (u : Modes r) :=
  Function.update W i (Function.update (W i) j u)

theorem shape_replace (W : Rows r) (i : Fin r) (b : Fin r → Modes r) :
    shape (Function.update W i b) = Function.update (shape W) i (entries b) := by sorry

theorem factor_replace (W : Rows r) (i : Fin r) (b : Fin r → Modes r) :
    rowProduct (Function.update W i b) = rest W i * actRow b 1 ∅ := by sorry

theorem read_replace (W : Rows r) (i : Fin r) (b : Fin r → Modes r) (f : Group r → ℂ) :
    expandRows f (Function.update W i b) =
      rest W i * actRow b (fun J => f (Function.update (shape W) i J)) ∅ := by sorry

theorem expand_copy (W : Rows r) (i : Fin r) (u v : Modes r) (f : Group r → ℂ) :
    expandRows (Transfer.copyUnit i u v f) W =
      ∑ j, if W i j = v then expandRows f (replace W i j u) else 0 := by sorry

theorem expand_collective (W : Rows r) (u v : Modes r) (f : Group r → ℂ) :
    expandRows (collective u v f) W =
      ∑ i, ∑ j, if W i j = v then expandRows f (replace W i j u) else 0 := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Mask Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Embedding a physical pair in one arbitrary retained control sector, with its exact real-time action. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.ExteriorMask
open Tableaux SiteWidth PulseSlot.Masked QueryPhysical
open HaarPair (Joint)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {p k l K b n D : ℕ} {s t : Finset (Fin n)}

open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState)
open NandCompiler (ket)
open OriginalAlphabet.Retained (evolution)

theorem slot (c : Controls p K) (hu : |ElementaryFixed.val c.1| ≤ 1)
    (hk : (left c).card = k) (hl : (right c).card = l)
    (hb : 0 < b) (z : Rest (left c) (right c) b) (τ : ℝ)
    (f : Word k b → Word l b → Word (K+K) b)
    (hf : ∀ i j, merge (left c) (right c) z (i ∘ Fin.cast hk) (j ∘ Fin.cast hl) = f i j)
    (x : HaarPair.Space k l b D) :
    ∃ v : Sections p K b, Supported D v ∧ (∀ d, v d ≠ 0 → d = c) ∧
      ‖nativeState v‖ = ‖x‖ ∧
      nativeState v = ∑ i : Word k b × Word l b, x.val i • ket (nativeCode c (f i.1 i.2)) ∧
      nativeState (pulse D (fun _ => τ) v) = ∑ i : Word k b × Word l b,
        (evolution k l b D c.2.1 τ x).val i • ket (nativeCode c (f i.1 i.2)) := by sorry

end FourierSchur.ExteriorMask

end
end
