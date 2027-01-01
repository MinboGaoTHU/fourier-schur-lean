import Reference.ExteriorPowers.ExteriorFlowDockActive
import Reference.AlphabetCircuits.RestoreDense
import Reference.Interactions.NextBandFinish
import Reference.ExteriorPowers.ExteriorTintOperationPrint
import Reference.ExteriorPowers.ExteriorFlowFlags
import Reference.CollectiveSwaps.WideCeiling
import Reference.CollectiveSwaps.WideOutput

-- Exterior Tint Socket
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Basis-level loading into the selected bank. The complementary bits
are specified by the true complement of the physical wire injection. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model NandCompiler OriginalAlphabet
open ExteriorHaar (W Register)
open ExteriorTint.Masked
open PulseSlot.Variable (Frame)
open PulseSlot.Variable.Physical.Masked
open PulseRoute (Source)
open BitCircuit (code)
open ExteriorJoin (timeBits)
open ExteriorCompress (longWidth)
open ShuffleLift (slot slot_run slot_ket)
open ExteriorDual.Dense (bankBits row_fits allocated)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {n K k l p w b j m : ℕ}

abbrev wiring (K j w b p n : ℕ) (q h : Bool) :=
  ExteriorDual.Select.pins (timeBits p) (wordSize K j w) (Link.scratch K)
    (traySize j w) (workSize K j w b p n) q h (wordFits K j w b p n) (workFits K j w b p n)

abbrev socket (K j w b p n : ℕ) (q h : Bool) :=
  BinaryQFT.localLayout (wiring K j w b p n q h)

abbrev remainderWidth (K j w b p n : ℕ) (q h : Bool) :=
  BinaryQFT.auxCount (wiring K j w b p n q h)

abbrev bulk (K j w b p n : ℕ) :=
  ExteriorDual.Dense.active (timeBits p) (2^j) (longWidth (2^w)) (allocated K (2^j) w b p n)

def payload (h : Bool) (c : Frame j w K k) (f : Frame j w K l) (z : BinaryLabel k l j w) :
    Source (j+1) w K :=
  if h then Link.source (f.fill z.2.2) else Link.source (c.fill z.2.1)

def remainder (b n : ℕ) (t : ElementaryFixed.W p) (q h : Bool)
    (c : Frame j w K k) (f : Frame j w K l) (z : BinaryLabel k l j w) :=
  (splitBits (socket K j w b p n q h) (wide b n t c f z)).1

theorem socket_active (b n : ℕ) (t : ElementaryFixed.W p) (q h : Bool)
    (c : Frame j w K k) (f : Frame j w K l) (z : BinaryLabel k l j w) :
    (splitBits (socket K j w b p n q h) (wide b n t c f z)).2 =
      join (join (code t) (signals z.1 q))
        (PulseSlot.padInput (wordFits K j w b p n) (Unpack.plain (payload h c f z))) := by sorry

def positioned (b n p : ℕ) (q h : Bool) (u : Bits (remainderWidth K j w b p n q h))
    (y : Source (j+1) w K) :
    Space (bulk K j w b p n) →ₗᵢ[ℂ] Space (wideSize K j w b p n) :=
  (slot (socket K j w b p n q h) u).comp
    (ExteriorDual.Dense.installed p (longWidth (2^w)) (row_fits K (2^j) w b p n) rfl y)

theorem positioned_ket (b n : ℕ) (t : ElementaryFixed.W p) (q h : Bool)
    (c : Frame j w K k) (f : Frame j w K l) (z : BinaryLabel k l j w) :
    let y := payload h c f z
    let u := remainder b n t q h c f z
    positioned b n p q h u y (ket (gathered b n t q z.1 y)) = ket (wide b n t c f z) := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Remainder
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Stability of the exact complementary wires of the two selectors. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1450
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model NandCompiler
open ExteriorDual.Select (pins side sideAddr side_read pin_bank pin_word full)
open PulseSlot.Variable (Frame)
open PulseSlot.Variable.Physical.Masked
open ExteriorTint.Masked (groupWord)
open scoped Classical
variable {s d a e n u K k l p w b j : ℕ}

theorem at_join {x y : Bits s} {v z : Bits d} {i : Fin (s+d)}
    (hx : ∀ r, i = NandCompiler.left _ _ r → x r = y r) (hv : ∀ r, i = NandCompiler.right _ _ r → v r = z r) :
    join x v i = join y z i := by sorry

theorem at_other {x y x' y' : Bits d} {i : Fin (d+d)} (h : Bool)
    (he : side (!h) x y = side (!h) x' y') (hn : ∀ j, i ≠ sideAddr h j) :
    join x y i = join x' y' i := by sorry

theorem untouched (q h : Bool) (hu : d ≤ u) (hn : u-d ≤ n)
    (z : Bits s) (pad : Bits a) {x y x' y' : Bits d} {f g f' g' : Bits e}
    (hd : side (!h) x y = side (!h) x' y') (hb : side (!q) f g = side (!q) f' g') :
    let E := BinaryQFT.localLayout (pins s d a e n q h hu hn)
    (splitBits E (full n z x y pad f g)).1 = (splitBits E (full n z x' y' pad f' g')).1 := by sorry

theorem remainder_stable (b n : ℕ) (t : ElementaryFixed.W p)
    {q h : Bool} {a : Fin (2^j)} (c : Frame j w K k) (f : Frame j w K l)
    (z : Fiber k l (2^w) q h a) (x y : Fiber.Payload z) :
    remainder b n t q h c f (Fiber.restore z x) =
      remainder b n t q h c f (Fiber.restore z y) := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Orthogonal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Isometries of the row spaces into the full physical register.
Two different rows of the same selected group are separated either
by the idle word and tray, the retained sort record, or an idle row. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model NandCompiler OriginalAlphabet
open ExteriorHaar (W Register)
open ExteriorTint.Masked
open PulseSlot.Variable (Frame)
open PulseSlot.Variable.Physical.Masked
open PulseRoute (Source mask)
open BitCircuit (code)
open ExteriorJoin (timeBits)
open ExteriorCompress (longWidth)
open ShuffleLift (slot slot_run slot_ket slot_block)
open ExteriorDual.Dense (bankBits row_fits allocated requests)
open scoped Classical InnerProductSpace
attribute [local instance 9000] HaarLoops.space_complete
variable {n K k l p w b j m s : ℕ} {q h : Bool} {a : Fin (2^j)}

theorem slot_orthogonal (e : Layout n m s) {x y : Bits s} (hne : x ≠ y)
    (X Y : Space m) : ⟪slot e x X,slot e y Y⟫_ℂ = 0 := by sorry

def kept (b : ℕ) (y : Source (j+1) w K) :=
  Window.fixed (b^2) (requests (g:=2^j) (q:=j) rfl) y

theorem positioned_same (n p : ℕ) {y y' : Source (j+1) w K}
    (u : Bits (remainderWidth K j w b p n q h)) (he : kept b y = kept b y') :
    positioned b n p q h u y = positioned b n p q h u y' := by sorry

theorem positioned_orthogonal (n p : ℕ) {y y' : Source (j+1) w K}
    (u : Bits (remainderWidth K j w b p n q h)) (he : kept b y ≠ kept b y')
    (X Y : Space (bulk K j w b p n)) :
    ⟪positioned b n p q h u y X,positioned b n p q h u y' Y⟫_ℂ = 0 := by sorry

abbrev laneWidth (K w b p n : ℕ) (a : Fin (2^j)) :=
  BinaryQFT.auxCount (ExteriorDual.Dense.pins (timeBits p) (longWidth (2^w))
    (allocated K (2^j) w b p n) a)

def plant (a : Fin (2^j)) (q h : Bool)
    (u : Bits (remainderWidth K j w b p n q h)) (y : Source (j+1) w K)
    (r : Bits (laneWidth K w b p n a)) :
    Space (cardWidth p K (2^j) b (2^w) n) →ₗᵢ[ℂ] Space (wideSize K j w b p n) :=
  (positioned b n p q h u y).comp (slot (lane K w b p n a) r)

theorem plant_dichotomy (a : Fin (2^j)) (q h : Bool)
    (u u' : Bits (remainderWidth K j w b p n q h)) (y y' : Source (j+1) w K)
    (r r' : Bits (laneWidth K w b p n a)) :
    (plant a q h u y r = plant a q h u' y' r' ∧ mask y = mask y') ∨
      ∀ X Y, ⟪plant a q h u y r X,plant a q h u' y' r' Y⟫_ℂ = 0 := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Port
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The joined physical column of one fiber. The isometry embedding
it does not depend on the letters or exterior configuration changed
by the pulse. It is built from the actual sorting and selection maps. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 1550
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model NandCompiler OriginalAlphabet
open ExteriorHaar (W Register)
open ExteriorTint.Masked
open PulseSlot.Variable (Frame)
open PulseSlot.Variable.Physical.Masked
open PulseRoute (Source mask packed)
open BitCircuit (code)
open ExteriorJoin (timeBits)
open ExteriorCompress (longWidth)
open ShuffleLift (slot slot_run slot_ket)
open ExteriorDual.Dense (bankBits row_fits allocated requests)
open scoped Classical InnerProductSpace
attribute [local instance 9000] HaarLoops.space_complete
variable {n K k l p w b j m : ℕ} {q h : Bool} {a : Fin (2^j)}

namespace Fiber
variable (c : Frame j w K k) (f : Frame j w K l)
  (z : Fiber k l (2^w) q h a)

def source (s : Payload z) := payload h c f (restore z s)

theorem source_size (s : Payload z) :
    (packed (Link.group true a) (source c f z s)).1.card = size z := by sorry

theorem source_stays (s s' : Payload z) :
    Stay (Link.group true a) (source c f z s) (source c f z s') := by sorry

def deck (b n : ℕ) (t : ElementaryFixed.W p) (s : Payload z) :=
  gathered b n t q (setWord z.1.val q a s.2) (source c f z s)

theorem deck_active (n : ℕ) (t : ElementaryFixed.W p) (hz : size z ≤ b^2) (s : Payload z) :
    (splitBits (lane K w b p n a) (deck c f z b n t s)).2 =
      rowBits b n (Nat.two_pow_pos w) (count K z) t s.1 s.2 := by sorry

def port (b n : ℕ) (t : ElementaryFixed.W p) (s : Payload z) :=
  plant a q h (remainder b n t q h c f (restore z s)) (source c f z s)
    (splitBits (lane K w b p n a) (deck c f z b n t s)).1

theorem port_stable (n : ℕ) (t : ElementaryFixed.W p) (hz : size z ≤ b^2)
    (s s' : Payload z) : port c f z b n t s = port c f z b n t s' := by sorry

theorem port_ket (n : ℕ) (t : ElementaryFixed.W p) (hz : size z ≤ b^2) (s : Payload z) :
    port c f z b n t s (ket (rowBits b n (Nat.two_pow_pos w) (count K z) t s.1 s.2)) =
      ket (wide b n t c f (restore z s)) := by sorry

end Fiber
end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Port Orth
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Orthogonality on the full physical register. Equality of the
retained mask forces equality of the active counts. Setting the active
letters in both fibers to zero then forces equality of the labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 1550
noncomputable section
namespace FourierSchur.ExteriorTint.Local.Fiber
open Model NandCompiler OriginalAlphabet
open ExteriorTint.Masked
open PulseSlot.Variable (Frame)
open PulseSlot.Variable.Physical.Masked
open PulseRoute (Source mask packed)
open ExteriorDual.Dense (letterCount allocated)
open scoped Classical InnerProductSpace
attribute [local instance 9000] HaarLoops.space_complete
variable {n K k l p w b j : ℕ} {q h : Bool} {a : Fin (2^j)}

def base (z : Fiber k l (2^w) q h a) : Payload z :=
  ((fun _ => ⟨0,by positivity⟩),emptyField (2^w))

def baseCode (K j w b n : ℕ) (t : ElementaryFixed.W p) (m : ℕ) :=
  rowBits (m:=m) b n (Nat.two_pow_pos w) (RowMove.Field.label (letterCount K (2^j)) m) t
    (fun _ => ⟨0,by positivity⟩) (emptyField (2^w))

theorem base_ket (c : Frame j w K k) (f : Frame j w K l)
    (z : Fiber k l (2^w) q h a) (n : ℕ) (t : ElementaryFixed.W p) (hz : size z ≤ b^2) :
    port c f z b n t (base z) (ket (baseCode K j w b n t (size z))) =
      ket (wide b n t c f (restore z (base z))) := by sorry

theorem ports_orthogonal (c : Frame j w K k) (f : Frame j w K l)
    {z z' : Fiber k l (2^w) q h a} (n : ℕ) (t : ElementaryFixed.W p)
    (hz : size z ≤ b^2) (hz' : size z' ≤ b^2) (hneq : z ≠ z') :
    ∀ X Y, ⟪port c f z b n t (base z) X,port c f z' b n t (base z') Y⟫_ℂ = 0 := by sorry

end FourierSchur.ExteriorTint.Local.Fiber

end
end

-- Exterior Tint Drive
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Conjugating any prefix by the fixed preparation is convenient for
the error proof. The actual printed circuit prepares and unprepares
only once for the whole bank. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 1550
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model NandCompiler OriginalAlphabet
open ExteriorHaar (W)
open ExteriorTint.Masked
open PulseSlot.Variable (Frame)
open PulseRoute (Source)
open ExteriorJoin (timeBits)
open ExteriorCompress (longWidth)
open ExteriorDual.Dense (bankBits row_fits allocated requests installed action)
open ShuffleLift (slot_run)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {n K k l p w b j : ℕ} {q h : Bool} {a : Fin (2^j)}

def directed (K j w b p n : ℕ) (q h : Bool) (A : Circuit (bulk K j w b p n)) :
    Circuit (wideSize K j w b p n) :=
  let u := timeBits p + traySize j w
  let m := allocated K (2^j) w b p n
  Control.place (socket K j w b p n q h)
    (Unpack.shell u K (2^j+2^j) (j+1) w (b^2) ((2^j+2^j)*m)
      (Window.execute K (2^j+2^j) (j+1) w b u m (row_fits K (2^j) w b p n) A))

theorem directed_run (q h : Bool) (A : Circuit (bulk K j w b p n))
    (u : Bits (remainderWidth K j w b p n q h)) (y : Source (j+1) w K)
    (v : Space (bulk K j w b p n)) :
    run (directed K j w b p n q h A) (positioned b n p q h u y v) =
      positioned b n p q h u y (run A v) := by sorry

theorem directed_append (t : ElementaryFixed.W p) (q h : Bool) (c : Frame j w K k)
    (f : Frame j w K l) (A B : Circuit (bulk K j w b p n)) (x : W k l (2^j) (2^w)) :
    let F := directed K j w b p n q h
    let y := loadedSum b n t c f x
    run (F (A ++ B)) y = run (F B) (run (F A) y) := by sorry

theorem directed_nil (b n : ℕ) (t : ElementaryFixed.W p) (q h : Bool) (c : Frame j w K k)
    (f : Frame j w K l) (x : W k l (2^j) (2^w)) :
    run (directed K j w b p n q h []) (loadedSum b n t c f x) = loadedSum b n t c f x := by sorry

theorem directed_port (t : ElementaryFixed.W p) (c : Frame j w K k)
    (f : Frame j w K l) (z : Fiber k l (2^w) q h a) (s : Fiber.Payload z)
    (F : Circuit (cardWidth p K (2^j) b (2^w) n))
    (x : Space (cardWidth p K (2^j) b (2^w) n)) :
    let A := action (timeBits p) (longWidth (2^w)) (allocated K (2^j) w b p n) a F
    let T := Fiber.port c f z b n t s
    run (directed K j w b p n q h A) (T x) = T (run F x) := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Coherent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact column reconstruction and Pythagoras in the physical register.
An overfull group has zero local state on a good pulse prefix. No binary
tag is assumed to encode an overfull data word that was discarded. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 1550
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model NandCompiler OriginalAlphabet
open ExteriorHaar (W)
open ExteriorTint.Masked
open PulseSlot.Variable (Frame)
open ExteriorJoin (timeBits)
open ExteriorCompress (longWidth)
open ExteriorDual.Dense (allocated action)
open ElementaryFixed (quant)
open scoped Classical InnerProductSpace
attribute [local instance 9000] HaarLoops.space_complete
variable {n K k l p w b j m : ℕ} {q h : Bool} {a : Fin (2^j)}

theorem norm_sum_sq {I : Type} [Fintype I] (X : I → Space m)
    (h : ∀ i j, i ≠ j → ⟪X i,X j⟫_ℂ = 0) :
    ‖∑ i, X i‖^2 = ∑ i, ‖X i‖^2 := by sorry

namespace Fiber

def Fitting (b : ℕ) (q h : Bool) (a : Fin (2^j)) (x : W k l (2^j) (2^w)) :=
  ∀ z : Fiber k l (2^w) q h a, read z x ≠ 0 → size z ≤ b^2

theorem loaded_zero (K b n p : ℕ) (t : ℝ)
    {x : W k l (2^j) (2^w)} {z : Fiber k l (2^w) q h a} (hz : read z x = 0) :
    loaded K b n p t x z = 0 := by sorry

theorem decompose (n p : ℕ) (t : ℝ) (c : Frame j w K k) (f : Frame j w K l)
    {x : W k l (2^j) (2^w)} (hx : Fitting b q h a x) :
    loadedSum b n (quant p t) c f x =
      ∑ z : Fiber k l (2^w) q h a,
        port c f z b n (quant p t) (base z) (loaded K b n p t x z) := by sorry

theorem combine (n p : ℕ) (t : ℝ) (c : Frame j w K k) (f : Frame j w K l)
    {x y : W k l (2^j) (2^w)} (hx : Fitting b q h a x) (hy : Fitting b q h a y)
    (F : Circuit (cardWidth p K (2^j) b (2^w) n)) :
    let A := action (timeBits p) (longWidth (2^w)) (allocated K (2^j) w b p n) a F
    let H := directed K j w b p n q h A
    let B := loadedSum b n (quant p t) c f
    let L := loaded (a:=a) (q:=q) (w:=h) (k:=k) (l:=l) (r:=2^w) K b n p t
    ‖run H (B x) - B y‖^2 =
      ∑ z : Fiber k l (2^w) q h a, ‖run F (L x z) - L y z‖^2 := by sorry

end Fiber
end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Station
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One ordered sweep of the generated dense bank. Each local step is
bounded on the actual intermediate state, without multiplying by the
number of controls, letters or possible local lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5900
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 1600
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model OriginalAlphabet
open ExteriorHaar (W route routing rawGroups standardHamilton)
open ExteriorTint.Masked
open PulseSlot.Variable (Frame)
open ExteriorJoin (timeBits SwapAction tariff)
open ExteriorCompress (longWidth)
open ExteriorDual.Dense (allocated action relay aux_fits letterCount)
open ExteriorFlow (install install_data Choice)
open ElementaryFixed (quant)
open scoped Classical ExteriorHaar
attribute [local instance 9000] HaarLoops.space_complete
variable {n K k l p w b j R L : ℕ} {d : Bool} {v : Choice} {M ε t : ℝ}
    {x : W k l (2^j) (2^w)} {U : Circuit n}

abbrev stages (d : Bool) (v : Choice) (x : W k l (2^j) (2^w)) (t : ℝ) (G : List (Fin (2^j))) :=
  rawGroups k l (2^w) d v G t (route k l (routing (g:=2^j) (2^w) ⟨j,rfl⟩ d v) x)

def station (K j w b p R : ℕ) (hr : 2^w+2^w ≤ b) (d : Bool) (v : Choice)
    (U : Circuit n) (a : Fin (2^j)) : Circuit (bulk K j w b p n) :=
  action (timeBits p) (longWidth (2^w)) (allocated K (2^j) w b p n) a
    (relay p (letterCount K (2^j)) R (Nat.two_pow_pos w) (aux_fits hr) hr (v.1 && d) U)

theorem stage_fits (hL : 0 < L) (hM : 0 ≤ M) (hb : ((2^w : ℕ):ℝ) * M ≤ b)
    (hr : 2^w+2^w ≤ b) (ha : Alternating x)
    (hx : (install (g:=2^j) k l (2^w) ⟨j,rfl⟩ d v).bad (install_data v d) L b M x = 0)
    (G : List (Fin (2^j))) (a : Fin (2^j)) (t : ℝ) :
    Fiber.Fitting b v.2.1 v.1 a (stages d v x t G) := by sorry

theorem station_error (hL : 0 < L) (hM : 0 ≤ M) (hb : ((2^w : ℕ):ℝ) * M ≤ b)
    (hr : 2^w+2^w ≤ b) (hk : k ≤ K) (hl : l ≤ K) (ha : Alternating x)
    (hx : (install (g:=2^j) k l (2^w) ⟨j,rfl⟩ d v).bad (install_data v d) L b M x = 0)
    (hs : SwapAction U p (b^2) b ε) (hR : b = R*2^w) (hy : |t| ≤ 1) (hε : 0 ≤ ε)
    (c : Frame j w K k) (f : Frame j w K l)
    (G : List (Fin (2^j))) (a : Fin (2^j)) :
    let H := directed K j w b p n v.2.1 v.1 (station K j w b p R hr d v U a)
    let Y := fun G => loadedSum b n (quant p t) c f (stages d v x t G)
    ‖run H (Y G) - Y (a::G)‖ ≤ tariff p (max k l) R ε * ‖x‖ := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Sweep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Error for the ordered sweep and its single physical wrapper. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5900
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 1600
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model OriginalAlphabet
open ExteriorHaar (W route routing rawGroups standardHamilton)
open ExteriorTint.Masked
open PulseSlot.Variable (Frame)
open ExteriorJoin (timeBits SwapAction tariff)
open ExteriorCompress (longWidth)
open ExteriorDual.Dense (allocated action relay aux_fits letterCount)
open ExteriorFlow (install install_data Choice)
open ElementaryFixed (quant)
open scoped Classical ExteriorHaar
attribute [local instance 9000] HaarLoops.space_complete
variable {n K k l p w b j R L : ℕ} {d : Bool} {v : Choice} {M ε t : ℝ}
    {x : W k l (2^j) (2^w)} {U : Circuit n}

theorem bank_error (hL : 0 < L) (hM : 0 ≤ M) (hb : ((2^w : ℕ):ℝ) * M ≤ b)
    (hr : 2^w+2^w ≤ b) (hk : k ≤ K) (hl : l ≤ K) (ha : Alternating x)
    (hx : (install (g:=2^j) k l (2^w) ⟨j,rfl⟩ d v).bad (install_data v d) L b M x = 0)
    (hs : SwapAction U p (b^2) b ε) (hR : b = R*2^w) (hy : |t| ≤ 1) (hε : 0 ≤ ε)
    (c : Frame j w K k) (f : Frame j w K l) (G : List (Fin (2^j))) :
    let H := directed K j w b p n v.2.1 v.1
    let A := station K j w b p R hr d v U
    let Y := fun G => loadedSum b n (quant p t) c f (stages d v x t G)
    ‖run (H (G.reverse.flatMap A)) (Y []) - Y G‖ ≤
      (G.length:ℝ) * (tariff p (max k l) R ε * ‖x‖) := by sorry

theorem operation_error (hL : 0 < L) (hM : 0 ≤ M) (hb : ((2^w : ℕ):ℝ) * M ≤ b)
    (hr : 2^w+2^w ≤ b) (hk : k ≤ K) (hl : l ≤ K) (ha : Alternating x)
    (hx : (install (g:=2^j) k l (2^w) ⟨j,rfl⟩ d v).bad (install_data v d) L b M x = 0)
    (hs : SwapAction U p (b^2) b ε) (hR : b = R*2^w) (hy : |t| ≤ 1) (hε : 0 ≤ ε)
    (c : Frame j w K k) (f : Frame j w K l) :
    let F := operation K j w b p R hr d v U
    let B := input (workSize K j w b p n) (BitCircuit.code (quant p t)) c f
    let y := pulse (g:=2^j) ⟨j,rfl⟩ d v t x
    let δ := ((2^j:ℕ):ℝ) * (tariff p (max k l) R ε * ‖x‖)
    ‖run F (B x) - B y‖ ≤ δ ∧ ‖run (dagger F) (B y) - B x‖ ≤ δ := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Signed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reversing the sign of a pulse reverses the whole physical list
and keeps the stored time unchanged. The proof uses the inverse on
the good alternating subspace, not an assumed two-sided oracle. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 5900
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 1600
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model
open ExteriorHaar (W)
open ExteriorTint.Masked
open PulseSlot.Variable (Frame)
open ExteriorJoin (SwapAction tariff)
open ExteriorFlow (install install_data install_field Choice generator phase)
open ElementaryFixed (quant)
open DigitalPulse.Edge.Guard (Trace)
open scoped Classical ExteriorHaar
attribute [local instance 9000] HaarLoops.space_complete
variable {n K k l p w b j R L : ℕ} {d : Bool} {v : Choice} {M ε t : ℝ}
    {x : W k l (2^j) (2^w)} {U : Circuit n}

def issued (K j w b p R : ℕ) (hr : 2^w+2^w ≤ b) (d : Bool) (v : Choice)
    (rev : Bool) (U : Circuit n) :=
  let F := operation K j w b p R hr d v U
  if rev then dagger F else F

theorem issued_bill (K j w b p R : ℕ) (hr : 2^w+2^w ≤ b) (d : Bool) (v : Choice)
    (rev : Bool) (U : Circuit n) :
    let V := issued K j w b p R hr d v rev U
    (Trace U V (2^j * R) ∨ Trace (dagger U) V (2^j * R)) ∧
    ∃ i ≤ allowance K j w b p R, V.length = i + (2^j*R)*U.length ∧
      (dagger V).length = i + (2^j*R)*U.length := by sorry

theorem issued_error (hL : 0 < L) (hM : 0 ≤ M) (hb : ((2^w : ℕ):ℝ) * M ≤ b)
    (hr : 2^w+2^w ≤ b) (ha : Alternating x)
    (hx : (install (g:=2^j) k l (2^w) ⟨j,rfl⟩ d v).bad (install_data v d) L b M x = 0)
    (hs : SwapAction U p (b^2) b ε) (hR : b = R*2^w) (hy : |t| ≤ 1) (hε : 0 ≤ ε)
    (c : Frame j w K k) (f : Frame j w K l) (rev : Bool) :
    let F := issued K j w b p R hr d v rev U
    let B := input (workSize K j w b p n) (BitCircuit.code (quant p t)) c f
    let y := phase (generator k l (2^j) (2^w) d v) (-(if rev then -t else t)) x
    let δ := ((2^j:ℕ):ℝ) * (tariff p (max k l) R ε * ‖x‖)
    ‖run F (B x) - B y‖ ≤ δ ∧ ‖run (dagger F) (B y) - B x‖ ≤ δ := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Flow Dense
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Signed dispatch at the marks of the chronological Lie word. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open Model
open OriginalAlphabet.PulseAddress.Bank.All
open ExteriorTint.Masked (operationSize room workSize allowance)
open ExteriorTint.Local (issued issued_bill)
open HaarDynamics (PulseChoice)
open DigitalPulse.Edge.Guard (Trace)
variable {A C R B a : ℝ} {dual : Bool} {x n : ℕ}

def directed (K j w b p m : ℕ) (h : 2^w+2^w ≤ b) (dual : Bool) (F : Circuit n)
    (q : PulseChoice) : Circuit (operationSize K j w b p n) :=
  issued K j w b p m h dual (choice q) (reverse q) F

def dense (K j w b p m h : ℕ) (hb : 2^w+2^w ≤ b)
    (i : Fin (digits A C x)) (u : Fin (outer R a dual x))
    (Q : Circuit (width A C R B a dual x)) (F : Circuit n) :=
  clocked (B:=B) i u Q p (room K j w) (workSize K j w b p n) h
    (fun z => directed K j w b p m hb dual F (OriginalAlphabet.PulseAddress.choice (L x) z))

theorem directed_count (K j w b p m : ℕ) (h : 2^w+2^w ≤ b) (dual : Bool)
    (F : Circuit n) (q : PulseChoice) :
    let V := directed K j w b p m h dual F q
    (Trace F V (2^j*m) ∨ Trace (dagger F) V (2^j*m)) ∧
      V.length ≤ allowance K j w b p m + (2^j*m)*F.length := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Tint Signed Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The direction bit is computed from the request, independently
of the retained time. Both physical lists are generated uniformly. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open ExteriorTint.Masked
open Model Model.Generation OriginalAlphabet
open ExteriorDual
open ExteriorJoin (timeBits)
open PulseSlot.Variable.Physical.Masked
open ExteriorFlow (Choice)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical
variable {K J W B P R N : ℕ → ℕ} {D : ℕ → Bool} {V : ℕ → Choice}

theorem issued_print {I : ℕ → Bool} (hi : Fast I) (hk : Fast K) (hk₁ : ∀ z, 0 < K z)
    (hj : Small J) (hw : Small W) (hb : Fast B) (hp : Fast P)
    (hn : Fast N) (hr : Fast R) (hr₁ : ∀ z, 0 < R z)
    (h : ∀ z, 2^(W z)+2^(W z) ≤ B z) (hd : Fast D)
    (hc : Fast (fun z => (V z).1)) (ha : Fast (fun z => (V z).2.1))
    (hu : Fast (fun z => (V z).2.2.val))
    {U : ∀ z, Circuit (N z)} (hU : Uniform parameters N U) :
    let size := fun z => operationSize (K z) (J z) (W z) (B z) (P z) (N z)
    let F := fun z => issued (K z) (J z) (W z) (B z) (P z) (R z) (h z) (D z) (V z) (I z) (U z)
    Fast size ∧ Uniform parameters size F ∧ Uniform parameters size (fun z => dagger (F z)) := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Flow Dense Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform generation from the actual Lie mark, including the reversal bit. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6700
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 1320
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open Model Model.Generation EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open SmallUniform (indexed uniform_reindex)
open OriginalAlphabet.PulseAddress (fast_choice flip_fast)
open OriginalAlphabet.PulseAddress.Bank.All
open ExteriorTint.Masked (operationSize room workSize room_fast)
open ExteriorTint.Local (issued_print)
open HaarDynamics (PulseChoice)
variable {A C R B a : ℝ} {dual : Bool}

theorem channel_fast {V : ℕ → PulseChoice} (hv : Fast V) :
    Fast (fun z => (choice (V z)).2.2.val) ∧ Fast (fun z => reverse (V z)) := by sorry

variable {K J W Y P M H N X : ℕ → ℕ}

theorem directed_print (hk : Fast K) (hk₁ : ∀ z, 0 < K z)
    (hj : Small J) (hw : Small W) (hy : Fast Y) (hp : Fast P)
    (hn : Fast N) (hm : Fast M) (hm₁ : ∀ z, 0 < M z)
    (h : ∀ z, 2^(W z)+2^(W z) ≤ Y z) (dual : Bool)
    {V : ℕ → PulseChoice} (hv : Fast V) {F : ∀ z, Circuit (N z)}
    (hf : Uniform parameters N F) :
    Uniform parameters (fun z => operationSize (K z) (J z) (W z) (Y z) (P z) (N z))
      (fun z => directed (K z) (J z) (W z) (Y z) (P z) (M z) (h z) dual (F z) (V z)) := by sorry

theorem dense_print {Q : ∀ z, Circuit (width A C R B a dual z)}
    (hq : Uniform parameters _ Q) (hx : Fast X)
    {I : ∀ z, Fin (digits A C (X z))} {U : ∀ z, Fin (outer R a dual (X z))}
    (hi : Fast (fun z => (I z).val)) (hu : Fast (fun z => (U z).val))
    (hk : Fast K) (hk₁ : ∀ z, 0 < K z)
    (hj : Small J) (hw : Small W) (hy : Fast Y) (hp : Fast P)
    (hn : Fast N) (hm : Fast M) (hm₁ : ∀ z, 0 < M z) (hh : Fast H)
    (h : ∀ z, 2^(W z)+2^(W z) ≤ Y z)
    {F : ∀ z, Circuit (N z)} (hf : Uniform parameters N F) :
    let D := fun z => width A C R B a dual (X z) + (2*P z+4) + room (K z) (J z) (W z) +
      workSize (K z) (J z) (W z) (Y z) (P z) (N z) + H z
    let S := fun z => dense (B:=B) (K z) (J z) (W z) (Y z) (P z) (M z) (H z)
      (h z) (I z) (U z) (Q (X z)) (F z)
    Fast D ∧ Uniform parameters D S ∧ Uniform parameters D (fun z => dagger (S z)) := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Tint Masked Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual local call required by the clocked comparison. This
uses the true pulse tag and its reversal bit and the same time string
as the clock loader. The exponent and repetition count are explicit. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 5900
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 1600
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model
open ExteriorHaar (W)
open ExteriorTint.Masked
open PulseSlot.Variable (Frame)
open ExteriorJoin (SwapAction tariff)
open ExteriorFlow (generator phase)
open ExteriorFlow.Program (discard signed)
open ExteriorFlow.Timer (rack)
open HaarDynamics (PulseChoice)
open HaarFinalParam (degree)
open HaarTail (capacity)
open PaddedPhysical (countPower)
open ElementaryFixed (quant)
open scoped Classical ExteriorHaar
attribute [local instance 9000] HaarLoops.space_complete
variable {n K k l p w b j R L : ℕ} {d : Bool} {ε t δ : ℝ} {U : Circuit n}

def repeats (L : ℕ) := 2 * L^degree countPower

theorem capacity_fit (w L : ℕ) :
    capacity (2^w) L countPower = repeats L * 2^w := by sorry

theorem capacity_min (w : ℕ) (hL : 0 < L) :
    2^w+2^w ≤ capacity (2^w) L countPower := by sorry

theorem capacity_real (w L : ℕ) :
    ((2^w:ℕ):ℝ) * (L:ℝ)^degree countPower ≤ (capacity (2^w) L countPower:ℝ) := by sorry

def rate (j K p L : ℕ) (ε : ℝ) :=
  ((2^j:ℕ):ℝ) * tariff p K (repeats L) ε

theorem masked_step (hL : 0 < L) (hs : SwapAction U p ((capacity (2^w) L countPower)^2)
    (capacity (2^w) L countPower) ε) (hε : 0 ≤ ε) (ht : |t| ≤ 1)
    (c : Frame j w K k) (f : Frame j w K l) (hd : rate j (max k l) p L ε ≤ δ)
    (q : PulseChoice) {hg : ∃ m : ℕ, 2^j = 2^m}
    (x : W k l (2^j) (2^w)) (ha : Alternating x)
    (hx : discard k l (2^w) hg d L q x = 0) :
    let b := capacity (2^w) L countPower
    let v := ExteriorFlow.Program.choice q
    let F := issued K j w b p (repeats L) (capacity_min w hL) d v (ExteriorFlow.Program.reverse q) U
    let z := fun y => rack (workSize K j w b p n) (BitCircuit.code (quant p (t/2))) (shell c f y)
    ‖run F (z x) - z (phase (generator k l (2^j) (2^w) d v) (-(signed q (t/2))) x)‖ ≤
      δ * ‖x‖ := by sorry

end FourierSchur.ExteriorTint.Local

end
end
