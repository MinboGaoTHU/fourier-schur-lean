import FourierSchur.ExteriorPowers.ExteriorFlowDockActive
import FourierSchur.AlphabetCircuits.RestoreDense
import FourierSchur.Interactions.NextBandFinish
import FourierSchur.ExteriorPowers.ExteriorTintOperationPrint
import FourierSchur.ExteriorPowers.ExteriorFlowFlags
import FourierSchur.CollectiveSwaps.WideCeiling
import FourierSchur.CollectiveSwaps.WideOutput

-- Exterior Tint Socket
section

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
        (PulseSlot.padInput (wordFits K j w b p n) (Unpack.plain (payload h c f z))) := by
  have he : (splitBits (socket K j w b p n q h) (wide b n t c f z)).2 =
      wide b n t c f z ∘ wiring K j w b p n q h := by
    funext i
    rw [splitBits_active,socket,BinaryQFT.layout_active]
    rfl
  rw [he,wide,wiring,ExteriorDual.Select.full_read]
  cases q <;> cases h <;> rfl

def positioned (b n p : ℕ) (q h : Bool) (u : Bits (remainderWidth K j w b p n q h))
    (y : Source (j+1) w K) :
    Space (bulk K j w b p n) →ₗᵢ[ℂ] Space (wideSize K j w b p n) :=
  (slot (socket K j w b p n q h) u).comp
    (ExteriorDual.Dense.installed p (longWidth (2^w)) (row_fits K (2^j) w b p n) rfl y)

theorem positioned_ket (b n : ℕ) (t : ElementaryFixed.W p) (q h : Bool)
    (c : Frame j w K k) (f : Frame j w K l) (z : BinaryLabel k l j w) :
    let y := payload h c f z
    let u := remainder b n t q h c f z
    positioned b n p q h u y (ket (gathered b n t q z.1 y)) = ket (wide b n t c f z) := by
  intro y u
  let A := join (code t) (signals z.1 q)
  have he := ExteriorDual.Dense.positioned p (longWidth (2^w))
    (row_fits K (2^j) w b p n) rfl y (ket A)
  rw [ExteriorDual.Dense.bank_data,Interlock.prepend_join,
    ExteriorDual.Dense.physical,ReachPad_ket,Interlock.prepend_join] at he
  have hf :
      ExteriorDual.Dense.installed p (longWidth (2^w)) (row_fits K (2^j) w b p n)
        rfl y (ket (gathered b n t q z.1 y)) =
      ket ((splitBits (socket K j w b p n q h) (wide b n t c f z)).2) := by
    rw [socket_active]
    exact he
  change slot (socket K j w b p n q h) u
    (ExteriorDual.Dense.installed p (longWidth (2^w)) (row_fits K (2^j) w b p n)
      rfl y (ket (gathered b n t q z.1 y))) = _
  rw [hf,slot_ket]
  exact congrArg ket ((splitBits (socket K j w b p n q h)).symm_apply_apply (wide b n t c f z))

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Remainder
section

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
    join x v i = join y z i := by
  obtain ⟨r,rfl⟩ := (finSumFinEquiv : Fin s ⊕ Fin d ≃ _).surjective i
  cases r with
  | inl r =>
    change join x v (NandCompiler.left _ _ r) = join y z (NandCompiler.left _ _ r)
    rw [join_left,join_left,hx r rfl]
  | inr r =>
    change join x v (NandCompiler.right _ _ r) = join y z (NandCompiler.right _ _ r)
    rw [join_right,join_right,hv r rfl]

theorem at_other {x y x' y' : Bits d} {i : Fin (d+d)} (h : Bool)
    (he : side (!h) x y = side (!h) x' y') (hn : ∀ j, i ≠ sideAddr h j) :
    join x y i = join x' y' i := by
  cases h
  · exact at_join (fun j hj => (hn j hj).elim) (fun j _ => congrFun he j)
  exact at_join (fun j _ => congrFun he j) (fun j hj => (hn j hj).elim)

theorem untouched (q h : Bool) (hu : d ≤ u) (hn : u-d ≤ n)
    (z : Bits s) (pad : Bits a) {x y x' y' : Bits d} {f g f' g' : Bits e}
    (hd : side (!h) x y = side (!h) x' y') (hb : side (!q) f g = side (!q) f' g') :
    let E := BinaryQFT.localLayout (pins s d a e n q h hu hn)
    (splitBits E (full n z x y pad f g)).1 = (splitBits E (full n z x' y' pad f' g')).1 := by
  intro E
  funext i
  rw [splitBits_inactive,splitBits_inactive]
  have hp (r : Fin (s+e+u)) : E (.inr i) ≠ pins s d a e n q h hu hn r := by
    change E (.inr i) ≠ _
    have ho : E (.inl r) = pins s d a e n q h hu hn r := BinaryQFT.layout_active _ _
    rw [← ho]
    exact fun h' => by have hh := E.injective h'; contradiction
  unfold full
  refine at_join (fun i₀ h₀ => ?_) (fun _ _ => rfl)
  refine at_join (fun _ _ => rfl) (fun i₁ h₁ => ?_)
  refine at_join (fun i₂ h₂ => ?_) (fun i₂ h₂ => ?_)
  · refine at_join (fun i₃ h₃ => ?_) (fun _ _ => rfl)
    refine at_other h hd fun r hr => hp (NandCompiler.right _ _ (Fin.castLE hu r)) ?_
    rw [pin_word,h₀,h₁,h₂,h₃,hr]
  refine at_other q hb fun r hr => hp (NandCompiler.left _ _ (NandCompiler.right _ _ r)) ?_
  rw [pin_bank,h₀,h₁,h₂,hr]

theorem remainder_stable (b n : ℕ) (t : ElementaryFixed.W p)
    {q h : Bool} {a : Fin (2^j)} (c : Frame j w K k) (f : Frame j w K l)
    (z : Fiber k l (2^w) q h a) (x y : Fiber.Payload z) :
    remainder b n t q h c f (Fiber.restore z x) =
      remainder b n t q h c f (Fiber.restore z y) := by
  unfold remainder socket wide wiring
  apply untouched
  · cases h <;> rfl
  change side (!q) (signals (setWord z.1.val q a x.2) false)
      (signals (setWord z.1.val q a x.2) true) =
    side (!q) (signals (setWord z.1.val q a y.2) false)
      (signals (setWord z.1.val q a y.2) true)
  have hs (t : Bool) (ht : t ≠ q) :
      signals (setWord z.1.val q a x.2) t = signals (setWord z.1.val q a y.2) t := by
    unfold signals
    apply congrArg _
    funext i
    have he : (t,i) ≠ (q,a) := fun e => ht (Prod.mk.inj e).1
    rw [stay_group z.1.val he,stay_group z.1.val he]
  cases q
  · exact hs true (by decide)
  exact hs false (by decide)

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Orthogonal
section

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
    (X Y : Space m) : ⟪slot e x X,slot e y Y⟫_ℂ = 0 := by
  rw [← (Model.split e).inner_map_map,PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [slot_block,slot_block]
  by_cases hi : i = x
  · rw [if_neg (show i ≠ y from fun hy => hne (hi.symm.trans hy)),inner_zero_right]
  rw [if_neg hi,inner_zero_left]

def kept (b : ℕ) (y : Source (j+1) w K) :=
  Window.fixed (b^2) (requests (g:=2^j) (q:=j) rfl) y

theorem positioned_same (n p : ℕ) {y y' : Source (j+1) w K}
    (u : Bits (remainderWidth K j w b p n q h)) (he : kept b y = kept b y') :
    positioned b n p q h u y = positioned b n p q h u y' := by
  unfold kept at he
  unfold positioned ExteriorDual.Dense.installed Window.embed
  rw [he]

theorem positioned_orthogonal (n p : ℕ) {y y' : Source (j+1) w K}
    (u : Bits (remainderWidth K j w b p n q h)) (he : kept b y ≠ kept b y')
    (X Y : Space (bulk K j w b p n)) :
    ⟪positioned b n p q h u y X,positioned b n p q h u y' Y⟫_ℂ = 0 := by
  have apply_comp {a b c : ℕ} (f : Space b →ₗᵢ[ℂ] Space c)
      (g : Space a →ₗᵢ[ℂ] Space b) (v : Space a) : (f.comp g) v = f (g v) := rfl
  simp only [positioned,ExteriorDual.Dense.installed,Window.embed_apply,
    apply_comp,LinearIsometry.inner_map_map]
  exact slot_orthogonal _ he _ _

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
      ∀ X Y, ⟪plant a q h u y r X,plant a q h u' y' r' Y⟫_ℂ = 0 := by
  have apply_comp {a b c : ℕ} (f : Space b →ₗᵢ[ℂ] Space c)
      (g : Space a →ₗᵢ[ℂ] Space b) (v : Space a) : (f.comp g) v = f (g v) := rfl
  by_cases hu : u = u'
  · subst u'
    by_cases hf : kept b y = kept b y'
    · have hs := positioned_same n p u hf
      by_cases hr : r = r'
      · subst r'
        exact Or.inl ⟨by rw [plant,plant,hs],fixed_mask (q:=requests (g:=2^j) (q:=j) rfl) (B:=b^2) hf⟩
      right
      intro X Y
      simp only [plant,hs,apply_comp,
        LinearIsometry.inner_map_map]
      exact slot_orthogonal _ hr _ _
    exact Or.inr fun X Y => positioned_orthogonal n p u hf _ _
  right
  intro X Y
  simp only [plant,positioned,apply_comp]
  exact slot_orthogonal (socket K j w b p n q h) hu _ _

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Port
section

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
    (packed (Link.group true a) (source c f z s)).1.card = size z := by
  cases h
  · exact (packed_masked a c z.2.2.1 z.2.2.2.val z.2.2.2.property s.1).1
  exact (packed_masked a f z.2.2.1 z.2.2.2.val z.2.2.2.property s.1).1

theorem source_stays (s s' : Payload z) :
    Stay (Link.group true a) (source c f z s) (source c f z s') := by
  cases h
  · exact stay_masked a c z.2.2.1 z.2.2.2.val s.1 s'.1
  exact stay_masked a f z.2.2.1 z.2.2.2.val s.1 s'.1

def deck (b n : ℕ) (t : ElementaryFixed.W p) (s : Payload z) :=
  gathered b n t q (setWord z.1.val q a s.2) (source c f z s)

theorem deck_active (n : ℕ) (t : ElementaryFixed.W p) (hz : size z ≤ b^2) (s : Payload z) :
    (splitBits (lane K w b p n a) (deck c f z b n t s)).2 =
      rowBits b n (Nat.two_pow_pos w) (count K z) t s.1 s.2 := by
  cases h
  · exact lane_payload n t q z.1.val a c z.2.2.1 hz z.2.2.2.val z.2.2.2.property s.1 s.2
  exact lane_payload n t q z.1.val a f z.2.2.1 hz z.2.2.2.val z.2.2.2.property s.1 s.2

def port (b n : ℕ) (t : ElementaryFixed.W p) (s : Payload z) :=
  plant a q h (remainder b n t q h c f (restore z s)) (source c f z s)
    (splitBits (lane K w b p n a) (deck c f z b n t s)).1

theorem port_stable (n : ℕ) (t : ElementaryFixed.W p) (hz : size z ≤ b^2)
    (s s' : Payload z) : port c f z b n t s = port c f z b n t s' := by
  have hs := source_stays c f z s s'
  have he : kept b (source c f z s) = kept b (source c f z s') :=
    hs.fixed (requests_unique rfl) (requests_total rfl) ((source_size c f z s).le.trans hz)
  have hr :
      (splitBits (lane K w b p n a) (deck c f z b n t s)).1 =
      (splitBits (lane K w b p n a) (deck c f z b n t s')).1 :=
    lane_rest n t q z.1.val a hs s.2 s'.2
  unfold port plant
  rw [hr,remainder_stable b n t c f z s s',positioned_same n p _ he]

theorem port_ket (n : ℕ) (t : ElementaryFixed.W p) (hz : size z ≤ b^2) (s : Payload z) :
    port c f z b n t s (ket (rowBits b n (Nat.two_pow_pos w) (count K z) t s.1 s.2)) =
      ket (wide b n t c f (restore z s)) := by
  have apply_comp {a b c : ℕ} (f : Space b →ₗᵢ[ℂ] Space c)
      (g : Space a →ₗᵢ[ℂ] Space b) (v : Space a) : (f.comp g) v = f (g v) := rfl
  rewrite [← deck_active c f z n t hz s,port,plant,apply_comp,slot_ket]
  have he := (splitBits (lane K w b p n a)).symm_apply_apply (deck c f z b n t s)
  unfold Control.pack
  rw [he]
  exact positioned_ket b n t q h c f (restore z s)

end Fiber
end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Port Orth
section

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
      ket (wide b n t c f (restore z (base z))) :=
  port_ket c f z n t hz (base z)

theorem ports_orthogonal (c : Frame j w K k) (f : Frame j w K l)
    {z z' : Fiber k l (2^w) q h a} (n : ℕ) (t : ElementaryFixed.W p)
    (hz : size z ≤ b^2) (hz' : size z' ≤ b^2) (hneq : z ≠ z') :
    ∀ X Y, ⟪port c f z b n t (base z) X,port c f z' b n t (base z') Y⟫_ℂ = 0 := by
  have hh :
      (port c f z b n t (base z) = port c f z' b n t (base z') ∧
        mask (source c f z (base z)) = mask (source c f z' (base z'))) ∨
      ∀ X Y, ⟪port c f z b n t (base z) X,port c f z' b n t (base z') Y⟫_ℂ = 0 :=
    plant_dichotomy (K:=K) (w:=w) (b:=b) (p:=p) (n:=n) a q h _ _ _ _ _ _
  rcases hh with ⟨he,hm⟩|ho
  · exfalso
    have hs : size z = size z' := by
      rw [← source_size c f z (base z),← source_size c f z' (base z')]
      apply congrArg Finset.card
      ext i
      rw [PulseRoute.packed_mem,PulseRoute.packed_mem,hm]
    have hb := base_ket c f z n t hz
    rw [he,hs,base_ket c f z' n t hz'] at hb
    exact hneq (restore_inj (wide_inj b n t c f (SmallUniform.ket_inj hb.symm)))
  exact ho

end FourierSchur.ExteriorTint.Local.Fiber

end
end

-- Exterior Tint Drive
section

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
      positioned b n p q h u y (run A v) := by
  have apply_comp {a b c : ℕ} (f : Space b →ₗᵢ[ℂ] Space c)
      (g : Space a →ₗᵢ[ℂ] Space b) (v : Space a) : (f.comp g) v = f (g v) := rfl
  rewrite [positioned,apply_comp,apply_comp,directed,slot_run]
  apply congrArg _
  let s := timeBits p + traySize j w
  let m := allocated K (2^j) w b p n
  let P := Window.prepare s ((2^j+2^j)*m) K (2^j+2^j) (j+1) w (b^2)
  let E := Window.embed s (row_fits K (2^j) w b p n) (requests (q:=j) rfl) y
  let T := Unpack.change s K (2^j+2^j) (j+1) w (b^2) ((2^j+2^j)*m)
  change run _ (T ((run P).symm (E v))) = T ((run P).symm (E (run A v)))
  unfold T
  rw [Unpack.same_run]
  apply congrArg _
  unfold P E
  rw [Window.execute,Window.wrap,run_append,run_append,LinearIsometryEquiv.apply_symm_apply,
    Window.spun,run_dagger]

theorem directed_append (t : ElementaryFixed.W p) (q h : Bool) (c : Frame j w K k)
    (f : Frame j w K l) (A B : Circuit (bulk K j w b p n)) (x : W k l (2^j) (2^w)) :
    let F := directed K j w b p n q h
    let y := loadedSum b n t c f x
    run (F (A ++ B)) y = run (F B) (run (F A) y) := by
  intro F y
  unfold y loadedSum F
  rw [map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul,map_smul,map_smul,← positioned_ket b n t q h c f z,
    directed_run,directed_run,directed_run,run_append]

theorem directed_nil (b n : ℕ) (t : ElementaryFixed.W p) (q h : Bool) (c : Frame j w K k)
    (f : Frame j w K l) (x : W k l (2^j) (2^w)) :
    run (directed K j w b p n q h []) (loadedSum b n t c f x) = loadedSum b n t c f x := by
  rw [loadedSum,map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul,← positioned_ket b n t q h c f z,directed_run]
  rfl

theorem directed_port (t : ElementaryFixed.W p) (c : Frame j w K k)
    (f : Frame j w K l) (z : Fiber k l (2^w) q h a) (s : Fiber.Payload z)
    (F : Circuit (cardWidth p K (2^j) b (2^w) n))
    (x : Space (cardWidth p K (2^j) b (2^w) n)) :
    let A := action (timeBits p) (longWidth (2^w)) (allocated K (2^j) w b p n) a F
    let T := Fiber.port c f z b n t s
    run (directed K j w b p n q h A) (T x) = T (run F x) := by
  intro A T
  unfold T Fiber.port plant A action lane
  have apply_comp {a b c : ℕ} (f : Space b →ₗᵢ[ℂ] Space c)
      (g : Space a →ₗᵢ[ℂ] Space b) (v : Space a) : (f.comp g) v = f (g v) := rfl
  rw [apply_comp,apply_comp,directed_run,slot_run]

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Coherent
section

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
    ‖∑ i, X i‖^2 = ∑ i, ‖X i‖^2 := by
  simp only [norm_sq_eq_re_inner (𝕜:=ℂ)]
  rw [sum_inner,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  exact fun j _ hj => h i j hj.symm

namespace Fiber

def Fitting (b : ℕ) (q h : Bool) (a : Fin (2^j)) (x : W k l (2^j) (2^w)) :=
  ∀ z : Fiber k l (2^w) q h a, read z x ≠ 0 → size z ≤ b^2

theorem loaded_zero (K b n p : ℕ) (t : ℝ)
    {x : W k l (2^j) (2^w)} {z : Fiber k l (2^w) q h a} (hz : read z x = 0) :
    loaded K b n p t x z = 0 := by
  rw [loaded,hz,rowBlock_zero]

theorem decompose (n p : ℕ) (t : ℝ) (c : Frame j w K k) (f : Frame j w K l)
    {x : W k l (2^j) (2^w)} (hx : Fitting b q h a x) :
    loadedSum b n (quant p t) c f x =
      ∑ z : Fiber k l (2^w) q h a,
        port c f z b n (quant p t) (base z) (loaded K b n p t x z) := by
  unfold loadedSum
  rw [assemble q h a x (fun i => ket (wide b n (quant p t) c f i))]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : read z x = 0
  · rw [loaded_zero K b n p t hz,map_zero]
    simp only [hz,PiLp.zero_apply,zero_smul,Finset.sum_const_zero]
  have hf := hx z hz
  rw [loaded,rowBlock_expand,map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul,port_stable c f z n (quant p t) hf (base z) s,
    port_ket c f z n (quant p t) hf s]

theorem combine (n p : ℕ) (t : ℝ) (c : Frame j w K k) (f : Frame j w K l)
    {x y : W k l (2^j) (2^w)} (hx : Fitting b q h a x) (hy : Fitting b q h a y)
    (F : Circuit (cardWidth p K (2^j) b (2^w) n)) :
    let A := action (timeBits p) (longWidth (2^w)) (allocated K (2^j) w b p n) a F
    let H := directed K j w b p n q h A
    let B := loadedSum b n (quant p t) c f
    let L := loaded (a:=a) (q:=q) (w:=h) (k:=k) (l:=l) (r:=2^w) K b n p t
    ‖run H (B x) - B y‖^2 =
      ∑ z : Fiber k l (2^w) q h a, ‖run F (L x z) - L y z‖^2 := by
  intro A H B L
  let D := fun z : Fiber k l (2^w) q h a => run F (L x z) - L y z
  let T := fun z : Fiber k l (2^w) q h a => port c f z b n (quant p t) (base z)
  have hz (z : Fiber k l (2^w) q h a) (hi : ¬ size z ≤ b^2) : D z = 0 := by
    have hx' : read z x = 0 := Classical.byContradiction fun h' => hi (hx z h')
    have hy' : read z y = 0 := Classical.byContradiction fun h' => hi (hy z h')
    unfold D L
    rw [loaded_zero K b n p t hx',loaded_zero K b n p t hy',map_zero,sub_zero]
  have ho (u v : Fiber k l (2^w) q h a) (hne : u ≠ v) :
      ⟪T u (D u),T v (D v)⟫_ℂ = 0 := by
    by_cases hu : size u ≤ b^2
    · by_cases hv : size v ≤ b^2
      · exact ports_orthogonal c f n (quant p t) hu hv hne _ _
      rw [hz v hv,map_zero,inner_zero_right]
    rw [hz u hu,map_zero,inner_zero_left]
  have he : run H (B x) - B y = ∑ z, T z (D z) := by
    unfold B
    rw [decompose n p t c f hx,decompose n p t c f hy,map_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold T D L H A
    rw [map_sub,directed_port]
  rw [he,norm_sum_sq _ ho]
  exact Finset.sum_congr rfl fun z _ => by rw [LinearIsometry.norm_map]

end Fiber
end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Station
section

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
    Fiber.Fitting b v.2.1 v.1 a (stages d v x t G) := by
  intro z
  exact (recovered_prefix hL hM hb hr (Fiber.clause z) z.1.val ha hx G t).2.2.1

theorem station_error (hL : 0 < L) (hM : 0 ≤ M) (hb : ((2^w : ℕ):ℝ) * M ≤ b)
    (hr : 2^w+2^w ≤ b) (hk : k ≤ K) (hl : l ≤ K) (ha : Alternating x)
    (hx : (install (g:=2^j) k l (2^w) ⟨j,rfl⟩ d v).bad (install_data v d) L b M x = 0)
    (hs : SwapAction U p (b^2) b ε) (hR : b = R*2^w) (hy : |t| ≤ 1) (hε : 0 ≤ ε)
    (c : Frame j w K k) (f : Frame j w K l)
    (G : List (Fin (2^j))) (a : Fin (2^j)) :
    let H := directed K j w b p n v.2.1 v.1 (station K j w b p R hr d v U a)
    let Y := fun G => loadedSum b n (quant p t) c f (stages d v x t G)
    ‖run H (Y G) - Y (a::G)‖ ≤ tariff p (max k l) R ε * ‖x‖ := by
  intro H Y
  let T := relay p (letterCount K (2^j)) R (Nat.two_pow_pos w) (aux_fits hr) hr (v.1 && d) U
  let y := stages d v x t G
  let y' := stages d v x t (a::G)
  let D := fun z : Fiber k l (2^w) v.2.1 v.1 a =>
    run T (Fiber.loaded K b n p t y z) - Fiber.loaded K b n p t y' z
  have ho : ∀ z, ‖D z‖ ≤ tariff p (max k l) R ε * ‖Fiber.read z y‖ := by
    intro z
    have hh := row_prefix hL hM hb hr (Fiber.clause z) z.1.val ha hx G hs
      (Fiber.count K z) (Fiber.fits z hk hl) (fun _ => rfl) hR hy
    have hm : tariff p (Fiber.size z) R ε ≤ tariff p (max k l) R ε :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Fiber.size_le z (le_max_left k l) (le_max_right k l))) (by positivity))
    exact hh.1.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  have hz := Fiber.defect (D:=D) y ho
  have hn : ‖y‖ = ‖x‖ := routed_norm ⟨j,rfl⟩ d v G t x
  rw [hn] at hz
  have hδ : 0 ≤ tariff p (max k l) R ε * ‖x‖ := by unfold tariff; positivity
  apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
  exact (Fiber.combine n p t c f (stage_fits hL hM hb hr ha hx G a t)
    (stage_fits hL hM hb hr ha hx (a::G) a t) T).trans_le hz

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Sweep
section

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
      (G.length:ℝ) * (tariff p (max k l) R ε * ‖x‖) := by
  intro H A Y
  induction G with
  | nil =>
    change ‖run (H []) (Y []) - Y []‖ ≤ _
    have he : run (H []) (Y []) = Y [] := directed_nil _ _ _ _ _ _ _ _
    rw [he,sub_self,norm_zero]
    simp
  | cons a G ih =>
    have he : (a::G).reverse.flatMap A = G.reverse.flatMap A ++ A a := by
      simp only [List.reverse_cons,List.flatMap_append,List.flatMap_singleton]
    have hc : run (H (G.reverse.flatMap A ++ A a)) (Y []) =
        run (H (A a)) (run (H (G.reverse.flatMap A)) (Y [])) :=
      directed_append _ _ _ _ _ _ _ _
    rw [he,hc,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (run (H (A a)) (Y G)) _).trans ?_
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact add_le_add ih (station_error hL hM hb hr hk hl ha hx hs hR hy hε c f G a)

theorem operation_error (hL : 0 < L) (hM : 0 ≤ M) (hb : ((2^w : ℕ):ℝ) * M ≤ b)
    (hr : 2^w+2^w ≤ b) (hk : k ≤ K) (hl : l ≤ K) (ha : Alternating x)
    (hx : (install (g:=2^j) k l (2^w) ⟨j,rfl⟩ d v).bad (install_data v d) L b M x = 0)
    (hs : SwapAction U p (b^2) b ε) (hR : b = R*2^w) (hy : |t| ≤ 1) (hε : 0 ≤ ε)
    (c : Frame j w K k) (f : Frame j w K l) :
    let F := operation K j w b p R hr d v U
    let B := input (workSize K j w b p n) (BitCircuit.code (quant p t)) c f
    let y := pulse (g:=2^j) ⟨j,rfl⟩ d v t x
    let δ := ((2^j:ℕ):ℝ) * (tariff p (max k l) R ε * ‖x‖)
    ‖run F (B x) - B y‖ ≤ δ ∧ ‖run (dagger F) (B y) - B x‖ ≤ δ := by
  intro F B y δ
  rw [reverse_defect,and_self]
  let G := (List.finRange (2^j)).reverse
  have hn : G.Nodup := List.nodup_reverse.mpr (List.nodup_finRange (2^j))
  have hf : ∀ i, i ∈ G := fun i => List.mem_reverse.mpr (List.mem_finRange i)
  have he := wrap_defect (BitCircuit.code (quant p t)) c f d v
    (inside K j w b p R hr d v U) G hn hf t x
  let H := directed K j w b p n v.2.1 v.1
  let A := station K j w b p R hr d v U
  let E := finCongr (total_size K j w b p n)
  let Y := fun G => loadedSum b n (quant p t) c f (stages d v x t G)
  have hi : inside K j w b p R hr d v U = PulseRoutePlace.relabel E (H (G.reverse.flatMap A)) := by
    unfold G
    rw [List.reverse_reverse]
    rfl
  have dh : ‖run F (B x) - B y‖ =
      ‖run (inside K j w b p R hr d v U) (PulseRoutePlace.transport E (Y [])) -
        PulseRoutePlace.transport E (Y G)‖ := by
    unfold Y E
    rw [loaded_table,loaded_table]
    exact he
  rw [dh,hi,PulseRoutePlace.run_relabel,← map_sub,LinearIsometryEquiv.norm_map]
  have h := bank_error hL hM hb hr hk hl ha hx hs hR hy hε c f G
  have hg : G.length = 2^j := by simp [G]
  simpa only [hg] using h

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Signed
section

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
      (dagger V).length = i + (2^j*R)*U.length := by
  obtain ⟨h₁,h₂,i,hi,he,hf⟩ := operation_bill K j w b p R hr d v U
  cases rev
  · exact ⟨Or.inl h₁,i,hi,he,hf⟩
  exact ⟨Or.inr h₂,i,hi,hf,(dagger_cost _).trans hf⟩

theorem issued_error (hL : 0 < L) (hM : 0 ≤ M) (hb : ((2^w : ℕ):ℝ) * M ≤ b)
    (hr : 2^w+2^w ≤ b) (ha : Alternating x)
    (hx : (install (g:=2^j) k l (2^w) ⟨j,rfl⟩ d v).bad (install_data v d) L b M x = 0)
    (hs : SwapAction U p (b^2) b ε) (hR : b = R*2^w) (hy : |t| ≤ 1) (hε : 0 ≤ ε)
    (c : Frame j w K k) (f : Frame j w K l) (rev : Bool) :
    let F := issued K j w b p R hr d v rev U
    let B := input (workSize K j w b p n) (BitCircuit.code (quant p t)) c f
    let y := phase (generator k l (2^j) (2^w) d v) (-(if rev then -t else t)) x
    let δ := ((2^j:ℕ):ℝ) * (tariff p (max k l) R ε * ‖x‖)
    ‖run F (B x) - B y‖ ≤ δ ∧ ‖run (dagger F) (B y) - B x‖ ≤ δ := by
  intro F B y δ
  rw [reverse_defect,and_self]
  unfold y
  rw [← ExteriorFlow.actual_generator k l (2^w) (g:=2^j) ⟨j,rfl⟩]
  cases rev
  · exact (operation_error hL hM hb hr c.le f.le ha hx hs hR hy hε c f).1
  let op := install (g:=2^j) k l (2^w) ⟨j,rfl⟩ d v
  let step := op.step (install_data v d) (install_field v d)
  let z := step (-t) x
  have hz : Alternating z := ha.pulse ⟨j,rfl⟩ d v (-t)
  have hk : op.bad (install_data v d) L b M z = 0 := by
    unfold z step
    rw [op.bad_step (install_data v d) (install_field v d),hx,map_zero]
  have hn : ‖z‖ = ‖x‖ := (step (-t)).norm_map x
  have hi : pulse (g:=2^j) ⟨j,rfl⟩ d v t z = x := by
    change step t (step (-t) x) = x
    unfold step
    rw [op.step_neg (install_data v d) (install_field v d),LinearIsometryEquiv.apply_symm_apply]
  have h := (operation_error hL hM hb hr c.le f.le hz hk hs hR hy hε c f).2
  rw [hi,hn] at h
  exact h

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Flow Dense
section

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
      V.length ≤ allowance K j w b p m + (2^j*m)*F.length := by
  obtain ⟨he,i,hi,hl,_⟩ := issued_bill K j w b p m h dual (choice q) (reverse q) F
  exact ⟨he,hl.trans_le (Nat.add_le_add_right hi _)⟩

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Tint Signed Print
section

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
    Fast size ∧ Uniform parameters size F ∧ Uniform parameters size (fun z => dagger (F z)) := by
  intro size F
  obtain ⟨hw',h₀,h₁⟩ := operation_print (V:=V) hk hk₁ hj hw hb hp hn hr hr₁ h hd hc ha hu hU
  have hf : Uniform parameters size F := Dynamic.either hw' h₁ h₀ hi
  exact ⟨hw',hf,TMAdjoint.uniform_dagger hf⟩

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Flow Dense Print
section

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
    Fast (fun z => (choice (V z)).2.2.val) ∧ Fast (fun z => reverse (V z)) := by
  have h₁ := hv.snd.snd.fst
  have h₂ := hv.snd.snd.snd
  have e : (fun z => (choice (V z)).2.2.val) =
      fun z => if (V z).2.2.1 then (if (V z).2.2.2 then 2 else 1)
        else (if (V z).2.2.2 then 3 else 0) := by
    funext z
    simp only [choice]
    split <;> split <;> rfl
  have r : (fun z => reverse (V z)) =
      fun z => if (V z).2.2.1 then !(V z).2.2.2 else false := by
    funext z
    unfold reverse
    cases (V z).2.2.1 <;> rfl
  rw [e,r]
  exact ⟨h₁.branch (h₂.branch (fast_const 2) (fast_const 1))
    (h₂.branch (fast_const 3) (fast_const 0)),h₁.branch (flip_fast h₂) (fast_const false)⟩

variable {K J W Y P M H N X : ℕ → ℕ}

theorem directed_print (hk : Fast K) (hk₁ : ∀ z, 0 < K z)
    (hj : Small J) (hw : Small W) (hy : Fast Y) (hp : Fast P)
    (hn : Fast N) (hm : Fast M) (hm₁ : ∀ z, 0 < M z)
    (h : ∀ z, 2^(W z)+2^(W z) ≤ Y z) (dual : Bool)
    {V : ℕ → PulseChoice} (hv : Fast V) {F : ∀ z, Circuit (N z)}
    (hf : Uniform parameters N F) :
    Uniform parameters (fun z => operationSize (K z) (J z) (W z) (Y z) (P z) (N z))
      (fun z => directed (K z) (J z) (W z) (Y z) (P z) (M z) (h z) dual (F z) (V z)) := by
  obtain ⟨hc,hr⟩ := channel_fast hv
  exact (issued_print (V:=fun z => choice (V z)) hr
    hk hk₁ hj hw hy hp hn hm hm₁ h (fast_const dual) hv.fst hv.snd.fst hc hf).2.1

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
    Fast D ∧ Uniform parameters D S ∧ Uniform parameters D (fun z => dagger (S z)) := by
  intro D S
  have hg := A2TMSqrt.power hj
  have hwk := (ExteriorDual.Dense.program_print hk hg hj.binary hw.binary (A2TMSqrt.power hw)
    hy hp hn hm (fun z => Nat.two_pow_pos (J z)) hm₁ h hf false).1
  let body := fun z i => directed (K z) (J z) (W z) (Y z) (P z) (M z) (h z) dual (F z)
    (OriginalAlphabet.PulseAddress.choice (L (X z)) i)
  have h₁ := TMPair.unpair.fst
  have hv := fast_choice.comp (((L_fast.comp hx).comp h₁).pair TMPair.unpair.snd)
  have hb : Uniform parameters _ (indexed body) :=
    directed_print (hk.comp h₁) (fun z => hk₁ z.unpair.1) (hj.comp h₁) (hw.comp h₁)
      (hy.comp h₁) (hp.comp h₁) (hn.comp h₁) (hm.comp h₁) (fun z => hm₁ z.unpair.1)
      (fun z => h z.unpair.1) dual hv (uniform_reindex hf h₁)
  exact clocked_print (J:=I) (V:=U) hq hx hp (room_fast hk hj hw) hwk hh hi hu hb

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Tint Masked Step
section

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
    capacity (2^w) L countPower = repeats L * 2^w := by
  unfold capacity repeats
  ring

theorem capacity_min (w : ℕ) (hL : 0 < L) :
    2^w+2^w ≤ capacity (2^w) L countPower := by
  unfold capacity
  rw [← two_mul]
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem capacity_real (w L : ℕ) :
    ((2^w:ℕ):ℝ) * (L:ℝ)^degree countPower ≤ (capacity (2^w) L countPower:ℝ) := by
  unfold capacity
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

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
      δ * ‖x‖ := by
  have ht' : |t/2| ≤ 1 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have hh := issued_error (v:=ExteriorFlow.Program.choice q) (d:=d)
    (M:=(L:ℝ)^degree countPower) hL (by positivity) (capacity_real w L)
    (capacity_min w hL) ha hx hs (capacity_fit w L) ht' hε c f (ExteriorFlow.Program.reverse q)
  exact hh.1.trans ((mul_assoc _ _ _).symm.trans_le
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _)))

end FourierSchur.ExteriorTint.Local

end
end
