import FourierSchur.AlphabetCircuits.ClockStamped
import FourierSchur.AlphabetCircuits.ClockFan
import FourierSchur.AlphabetCircuits.Generators
import FourierSchur.SparsePulses.PlaceProgram

-- Digital Pulse Edge TM Path Switch
section

/-! Swap an arbitrary pair of data wires under any compiled predicate that is unaffected by this exchange. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (changeBits)
def controlled (a b f : Fin N) (hab : a ≠ b) (ha : f ≠ a) (hb : f ≠ b) : Circuit N :=
  [controlNot a b hab] ++ triple f b a hb ha hab.symm ++ [controlNot a b hab]

theorem controlled_run (a b f : Fin N) (hab : a ≠ b) (ha : f ≠ a) (hb : f ≠ b)
    (x : Bits N) :
    run (controlled a b f hab ha hb) (ket x) = ket (changeBits x a b (x f)) := by
  rw [controlled,run_append,run_append,controlledNot_run,triple_action,controlledNot_run,
    Function.update_of_ne hab,Function.update_of_ne hb,
    Function.update_self,Function.update_self,Function.update_of_ne hab.symm,
    Function.update_self]
  congr 1
  funext u
  by_cases h₁ : u = a
  · subst u
    cases x f <;> cases hx : x a <;> cases hy : x b <;> simp [changeBits,hab,hx,hy]
  by_cases h₂ : u = b
  · subst u
    cases x f <;> cases hx : x a <;> cases hy : x b <;> simp [changeBits,hx,hy]
  cases x f <;> simp [changeBits,h₁,h₂]

theorem controlled_join (a b : Fin n) (f : Fin m) (hab : a ≠ b) (x : Bits n) (y : Bits m) :
    run (controlled (left n m a) (left n m b) (right n m f)
      (fun he => hab (left_inj _ _ he)) (separate _ _ _ _).symm (separate _ _ _ _).symm)
      (ket (join x y)) =
      ket (join (changeBits x a b (y f)) y) := by
  rw [controlled_run,join_right]
  congr 1
  cases y f
  · rfl
  apply bits_ext
  · intro i
    change Function.update (Function.update _ (left n m a) _) (left n m b) _ _ = _
    rw [join_left,join_left,join_left]
    by_cases hi : i = b
    · subst i; simp [changeBits]
    have hne : left n m i ≠ left n m b := fun h => hi (left_inj _ _ h)
    rw [Function.update_of_ne hne]
    by_cases hj : i = a
    · subst i; simp [changeBits,hi]
    have hne' : left n m i ≠ left n m a := fun h => hj (left_inj _ _ h)
    rw [Function.update_of_ne hne',join_left]
    simp [changeBits,hi,hj]
  intro i
  simp only [changeBits,if_true,Function.update_of_ne (separate _ _ _ _).symm,
    join_right]

def switch (h : Good n E) (a b : Fin n) (hab : a ≠ b) : Circuit (room n E) :=
  gate h ++ controlled (left n _ a) (left n _ b) (right n _ (tailBit E.cost))
    (fun he => hab (left_inj _ _ he)) (separate _ _ _ _).symm (separate _ _ _ _).symm ++ dagger (gate h)

theorem switch_cost (h : Good n E) (a b : Fin n) (hab : a ≠ b) :
    (switch h a b hab).length ≤ 24*E.cost+9 := by
  rw [switch,List.length_append,List.length_append,dagger_cost]
  have := (gate_cost h).2
  change (gate h).length+7+(gate h).length ≤ _
  omega

theorem switch_run (h : Good n E) (a b : Fin n) (hab : a ≠ b) (u : Bits n)
    (hx : ∀ i : Fin n, u i = x i.val)
    (hv : ∀ i : Fin n, changeBits u a b (E.test x) i = v i.val) (he : E.test v = E.test x) :
    run (switch h a b hab) (ReachPad (fits n E) (ket u)) =
      ReachPad (fits n E) (ket (changeBits u a b (E.test x))) := by
  rw [ReachPad_add,NandCompiler.clean_ket,NandCompiler.clean_ket,switch,run_append,run_append,
    gate_blank h x u hx,controlled_join a b _ hab]
  have ht : label E.cost (E.test x) (tailBit E.cost) = E.test x := Function.update_self _ _ _
  rw [ht,run_dagger]
  apply (run (gate h)).injective
  rw [LinearIsometryEquiv.apply_symm_apply,gate_blank h v _ hv,he]

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Echo
section

/-! The controlled tensor arm is itself compiled. The charged calls below are the
actual backward and selected sublists of the underlying tensor list. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

namespace Request
open Fan.Request
open PaddedPhysical (countPower)
open HaarFinalParam (power)

open Hot.Actual (fast_clog)
open PulseRoute (widthN)
open Cell (head restSize execute spanAll)
open DigitalPulse.Arithmetic (Request)
variable {side : Bool} {Z : Request → ℤ}
variable {F : ∀ z, Circuit (M z+1)}

open DigitalPulse.Edge.Guard (Trace inverted)
variable {N : ℕ}

open DigitalPulse.Edge.Echo.Local (trigger selected)
open DigitalPulse.Edge.Scanned (substitute local_marks)
variable {T₀ : ∀ z, Circuit (M z)}

theorem local_trace (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) (T : Circuit N) :
    let U := circuit Z A C a dual side V z (trigger T)
    let n := slots z*rounds z
    Trace (trigger T) U n ∧ Trace (dagger (trigger T)) (dagger U) n ∧
    Trace (dagger T) U n ∧ Trace T (dagger U) n ∧ Trace (selected T) U n ∧
    (trigger T).length ≤ 30*T.length := by
  have ht := calls Z A C a dual side V z (trigger T)
  have hx := substitute (local_marks T).1 ht
  have hy := substitute (local_marks T).2 ht
  rw [Nat.mul_one] at hx hy
  have hr := inverted hx
  rw [TMAdjoint.involutive] at hr
  exact ⟨ht,inverted ht,hx,hr,hy,(DigitalPulse.Edge.Echo.Local.trigger_bound T).2⟩

def assembled (A C a : ℝ) (dual flip side : Bool) (Z : Request → ℤ) (T₀ : ∀ z, Circuit (M z)) :=
  ∃ (P : Polynomial ℕ) (V : ∀ x, Circuit (Port.size A C a dual x)),
    let W := fun z => countWires A C a dual side z (M z+M z)
    let U := fun z => circuit Z A C a dual side V z (trigger (T₀ z))
    Fast W ∧ Generation.Uniform parameters W U ∧
    Generation.Uniform parameters W (fun z => dagger (U z)) ∧
    ∀ z : ℕ, let x := Fan.Request.input z
    let T := T₀ z
    let n := slots z * rounds z
    Trace (trigger T) (U z) n ∧ Trace (dagger (trigger T)) (dagger (U z)) n ∧
    Trace (dagger T) (U z) n ∧ Trace T (dagger (U z)) n ∧
    Trace (selected T) (U z) n ∧ (trigger T).length ≤ 30*T.length ∧
    (x.1 ≤ limit z → x.2.1 ≤ limit z → (power countPower:ℝ) ≤ a → 1 ≤ x.2.2.2.1 →
      (x.2.2.2.1:ℝ) ≤ Real.exp (a*x.2.2.1) → ∀ hL : 240 ≤ x.2.2.1,
      RationalPair.library.constant ≤ x.2.2.1 → 80*(a+1)+1 ≤ (x.2.2.1:ℝ) →
      ∀ hj : x.2.2.2.2 ≤ x.2.2.2.1,
      active Z A C a dual flip side V z (trigger T) hL hj ∧
      (drive A C a dual V z).length + (dagger (drive A C a dual V z)).length ≤
        limit z*P.eval x.2.2.1)

theorem assemble (A C a : ℝ) (dual flip side : Bool)
    (hZ : Fast Z) (hm : Fast M) (ht : Generation.Uniform parameters _ T₀) :
    assembled A C a dual flip side Z T₀ := by
  obtain ⟨P,V,hw,hu,hi,he⟩ := certified A C a dual flip side hZ (fadd hm hm)
    (DigitalPulse.Edge.Echo.Local.uniform_trigger ht)
  refine ⟨P,V,hw,hu,hi,?_⟩
  intro z
  obtain ⟨h,h',k,k',s,c⟩ := local_trace Z A C a dual side V z (T₀ z)
  exact ⟨h,h',k,k',s,c,(he z).2.2⟩

end Request
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Switch TM
section

/-! Output-sensitive binary generation of every data permutation controlled by a read-only predicate. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

variable {L W : ℕ → ℕ} {F : ℕ → Expr} {a b f : ∀ t, Fin (L t)}

theorem uniform_controlled (hn : Fast L)
    (ha : Fast (fun i => (a i).val)) (hb : Fast (fun i => (b i).val))
    (hf : Fast (fun i => (f i).val)) (hab : ∀ i, a i ≠ b i)
    (ha' : ∀ i, f i ≠ a i) (hb' : ∀ i, f i ≠ b i) :
    Uniform parameters L (fun i => controlled (a i) (b i) (f i) (hab i) (ha' i) (hb' i)) := by
  have hc := Binary.cnot_uniform hn ha hb hab
  exact TMAdjoint.uniform_append
    (TMAdjoint.uniform_append hc (uniform_triple hn hf hb ha hb' ha' (fun i => (hab i).symm))) hc

theorem uniform_switch (hn : Fast L) (he : Family F)
    (ha : Fast (fun i => (a i).val)) (hb : Fast (fun i => (b i).val))
    (h : ∀ i, Good (L i) (F i)) (hab : ∀ i, a i ≠ b i) :
    Uniform parameters (fun t => room (L t) (F t))
      (fun t => switch (h t) (a t) (b t) (hab t)) := by
  obtain ⟨hw,hg,hi⟩ := gate_uniform hn he.direct he.paired h
  let u := fun t => 1+scratchSize 0 (F t).cost
  have hc := uniform_controlled
    (a:=fun t => left (L t) (u t) (a t)) (b:=fun t => left (L t) (u t) (b t))
    (f:=fun t => right (L t) (u t) (tailBit (F t).cost)) hw ha hb
    (nplus hn (fast_const 1)) (fun t e => hab t (left_inj _ _ e))
    (fun t => (separate _ _ _ _).symm) (fun t => (separate _ _ _ _).symm)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hg hc) hi

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Accuracy
section

/-! A single generated coefficient function works for *any* supplied tensor
implementation satisfying the analytic accuracy on the indicated input code. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

namespace Request
open Fan.Request
open PaddedPhysical (countPower)
open HaarFinalParam (power)

open Hot.Actual (fast_clog)
open PulseRoute (widthN)
open Cell (head restSize execute spanAll)
open DigitalPulse.Arithmetic (Request)
variable {side : Bool} {Z : Request → ℤ}
variable {F : ∀ z, Circuit (M z+1)}

open DigitalPulse.Edge.Guard (Trace inverted)
variable {N : ℕ}

open DigitalPulse.Edge (fractional coefficient_plan denom)
open DigitalPulse.Arithmetic (work gain bankWord digits)
open DigitalPulse.Edge.Binary.Order (ordered tensor at_request cell)
open DigitalPulse.Edge.Guard (packetBits Solves)
open DigitalPulse.Edge.Echo.Local (trigger)
open RowMove.Matrix (inside extent good)
open PulseSlot (rowAccuracy callFactor)
open scoped Classical
variable {b q : ℕ}

def valid (Z : Request → ℤ) : Prop :=
  ∀ (r q d : ℕ), 0 < r → 0 < q → r ≤ 2^d → q ≤ 2^d →
    |gain r q (2*d) (work d) (bankWord Z (DigitalPulse.Arithmetic.key r q d)).toInt -
      (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹

theorem coefficients : ∃ Z : Request → ℤ, Fast Z ∧ valid Z := by
  obtain ⟨Z,hZ,_,_,he⟩ := coefficient_plan
  exact ⟨Z,hZ,he⟩

theorem cell_for {H Y L₀ : ℝ} (hZ : valid Z) (hH : 0 < H) (hY : 2 ≤ Y)
    (hL : 1 ≤ L₀) (hL' : 6*((H+2+4*Y+2)/Real.log 2 + 4) ≤ L₀)
    (g : ℕ) (hK : 0 < K) (hr : 0 < r) (hq : 0 < q)
    (hrb : 2*r ≤ b) (hb : 2 ≤ b)
    (hbe : (b:ℝ) ≤ Real.exp (Y*L₀)) (hqe : (q:ℝ) ≤ Real.exp (Y*L₀))
    (he : digits H Y L₀ = c)
    (T : Circuit N) (hw : packetBits b c ≤ N)
    (hT : Solves hb hw T (Real.exp (-(H+1+Y+2)*L₀))) :
    ∃ h : RowMove.Matrix.inside K r b c ≤ RowMove.Matrix.extent K r b q c (N+N),
      good Z (trigger (ordered (tensor b c) hw T)) g hrb hb h (Real.exp (-H*L₀)) := by
  obtain ⟨hd,hrd,hbd,hqd,hm,hδ⟩ := fractional hH hY hL hL' hrb hb hq hbe hqe
  rw [he] at hd hrd hbd hqd hm hδ
  have hz := hZ r q c hr hq hrd hqd
  obtain ⟨hu,hf⟩ := DigitalPulse.Edge.Echo.double (tensor b c) hT
    (DigitalPulse.Edge.Echo.slack_two (A:=H) (c:=Y) hL)
  obtain ⟨hp,_⟩ := at_request Z hr hrb hq hd
  obtain ⟨h,hs⟩ := cell g hK hr hq hd hrb hb hbd hm hz hp hu hf (Real.exp_pos _).le hδ
  exact ⟨h,hs⟩

end Request
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Sample
section

/-! Implement the signed matrix sample by the gate list itself. The only surviving work bit records a failed comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

structure Port (n : ℕ) where
  b : ℕ
  p : ℕ
  a : ℕ
  y : ℕ
  z : ℕ
  s : ℕ
  pos : 0 < p
  table : Binary.result b p ≤ n
  xa : a+Nat.clog 2 b ≤ n
  ya : y+Nat.clog 2 b ≤ n
  sel : z < n
  draw : s+p ≤ n

namespace Port
variable (P : Port n)

def test := check P.b P.p (Nat.clog 2 P.b) P.y P.a P.z P.s
def msb := fetch P.b P.p (Nat.clog 2 P.b) P.y P.a P.z (P.p-1)

theorem test_good : Good n P.test :=
  check_good P.table P.sel P.ya P.xa P.draw P.pos
theorem sign_good : Good n P.msb :=
  fetch_good P.table P.sel P.ya P.xa (Nat.sub_lt P.pos (by decide))

abbrev first := const true
abbrev mode := bit P.z

def width := max (max (room n first) (room n P.mode))
  (max (room n P.msb) (room n (neg P.test)))

theorem in₁ : room n first ≤ P.width :=
  (le_max_left _ _).trans (le_max_left _ _)
theorem in₂ : room n P.mode ≤ P.width :=
  (le_max_right _ _).trans (le_max_left _ _)
theorem in₃ : room n P.msb ≤ P.width :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem in₄ : room n (neg P.test) ≤ P.width :=
  (le_max_right _ _).trans (le_max_right _ _)

def program : Circuit P.width :=
  waves (constant true) (atom P.sel) P.sign_good P.in₁ P.in₂ P.in₃ ++
    widen P.in₄ (gate P.test_good.neg)

theorem pad : n ≤ P.width := (fits n (neg P.test)).trans P.in₄

def marked (d : Bits n) (b : Bool) :=
  ReachPad P.in₄ (ket (join d (label (neg P.test).cost b)))

theorem clean (d : Bits n) : P.marked d false = ReachPad P.pad (ket d) := by
  rw [marked,label_false,← NandCompiler.clean_ket,← ReachPad_add,ReachPad_comp]

theorem action (d : Bits n) (hd : ∀ i : Fin n, d i = x i.val) :
    run P.program (ReachPad P.pad (ket d)) =
      (phase (x P.z) * sign (P.msb.test x)) • P.marked d (!P.test.test x) := by
  have ha : amplitude true (x P.z) (P.msb.test x) = phase (x P.z) * sign (P.msb.test x) :=
    amplitude_eq true _ _
  rw [program,run_append,waves_run _ _ _ _ _ _ _ _ hd,map_smul]
  change amplitude true (x P.z) (P.msb.test x) • _ = _
  rw [ha,← ReachPad_comp (fits n (neg P.test)) P.in₄,widen_run,ReachPad_add,NandCompiler.clean_ket,
    gate_blank P.test_good.neg x d hd]
  rfl

theorem signed {H : Block P.b P.p} (h : packed H x)
    (i j : Fin (addresses P.b))
    (hy : Reads x P.y (Nat.clog 2 P.b) i.val) (ha : Reads x P.a (Nat.clog 2 P.b) j.val)
    {u : Fin (2^P.p)} (hu : Reads x P.s P.p u.val)
    (d : Bits n) (hd : ∀ t : Fin n, d t = x t.val) :
    let w := paddedPart H i.val j.val (x P.z)
    run P.program (ReachPad P.pad (ket d)) =
      (phase (x P.z) * sign w.msb) • P.marked d (!(passed w u)) := by
  intro w
  have he : P.test.test x = passed w u ∧ P.msb.test x = w.msb :=
    sample_action h P.z i j hy ha hu P.pos
  rw [P.action d hd,he.1,he.2]

end Port

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Threshold
section

/-! Exact agreement with the level, precision, capacity, and repetition count
used by the real-time pulse estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 185000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

namespace Request
open Fan.Request
open PaddedPhysical (countPower)
open HaarFinalParam (power)

open Hot.Actual (fast_clog)
open PulseRoute (widthN)
open Cell (head restSize execute spanAll)
open DigitalPulse.Arithmetic (Request)
variable {side : Bool} {Z : Request → ℤ}
variable {F : ∀ z, Circuit (M z+1)}

open DigitalPulse.Edge.Guard (Trace inverted)
variable {N : ℕ}

open DigitalPulse.Edge (fractional coefficient_plan denom)
open DigitalPulse.Arithmetic (work gain bankWord digits)
open DigitalPulse.Edge.Binary.Order (ordered tensor at_request cell)
open DigitalPulse.Edge.Guard (packetBits Solves)
open DigitalPulse.Edge.Echo.Local (trigger)
open RowMove.Matrix (inside extent good)
open PulseSlot (rowAccuracy callFactor)
open scoped Classical
variable {b q : ℕ}

def target (A a : ℝ) := PulseAddress.accuracy (Tape.inner A) a
def rate (A a : ℝ) := rowAccuracy a (target A a)
def groups (z : ℕ) := Moments.groupCount (limit z) (Fan.Request.exponent z)

theorem rate_pos (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) : 0 < rate A a := by
  have h := PulseAddress.accuracy_large (Tape.inner A) a
  unfold Tape.inner at h
  exact PulseSlot.rowAccuracy_pos ha (by unfold target Tape.inner; linarith)

theorem digit_count (A a : ℝ) (z : ℕ) :
    digits (rate A a) (callFactor a) (level z) = depth A a z :=
  PulseAddress.clock_eq (Tape.inner A) a (level z)

theorem positive_rank (z : ℕ) : 0 < rank z := Nat.pow_pos (by decide : 0 < 2)

theorem room (z : ℕ) (hL : 240 ≤ level z) : 2*rank z ≤ capacity z :=
  DigitalPulse.capacity_room (rank z) hL countPower

theorem two (z : ℕ) (hL : 240 ≤ level z) : 2 ≤ capacity z :=
  (Nat.le_mul_of_pos_right 2 (positive_rank z)).trans (room z hL)

theorem capacity_le (z : ℕ) (hL : 240 ≤ level z)
    (ha : (power countPower:ℝ) ≤ a) (hD : (dim z:ℝ) ≤ Real.exp (a*level z)) :
    (capacity z:ℝ) ≤ Real.exp (callFactor a*level z) :=
  DigitalPulse.capacity_exp (g:=groups z) (r:=rank z) (K:=limit z) (D:=dim z)
    rfl rfl hL ha hD

theorem rounds_le (z : ℕ) (hL : 1 ≤ (level z:ℝ)) (ha : (power countPower:ℝ) ≤ a) :
    (rounds z:ℝ) ≤ Real.exp (callFactor a*level z) := by
  rw [← rounds_eq]
  exact DigitalPulse.repeats_le hL (PulseSlot.callFactor_le ha)

end Request
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Sample TM
section

/-! A single binary TM2 printer, using no unitary advice, for the signed sample and its adjoint at any supplied physical addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

namespace Port
open OriginalAlphabet.Hot.Actual (fast_clog)
variable {L : ℕ → ℕ} {P : ∀ t, Port (L t)}

structure Addresses (P : ∀ t, Port (L t)) : Prop where
  length : Fast L
  b : Fast (fun t => (P t).b)
  p : Fast (fun t => (P t).p)
  a : Fast (fun t => (P t).a)
  y : Fast (fun t => (P t).y)
  z : Fast (fun t => (P t).z)
  s : Fast (fun t => (P t).s)

theorem Addresses.msb (h : Addresses P) : Family (fun t => (P t).msb) := by
  constructor
  · exact read_matrix h.b h.p (fast_clog.comp h.b) h.y h.a h.z
      (nat_sub.comp (h.p.pair (fast_const 1)))
  · have hi := TMPair.unpair.fst
    exact read_matrix (h.b.comp hi) (h.p.comp hi) (fast_clog.comp (h.b.comp hi))
      (h.y.comp hi) (h.a.comp hi) (h.z.comp hi)
      (nat_sub.comp ((h.p.comp hi).pair (fast_const 1)))

theorem Addresses.test (h : Addresses P) : Family (fun t => neg (P t).test) := by
  constructor
  · exact (check_print h.b h.p (fast_clog.comp h.b) h.y h.a h.z h.s).neg
  · have hi := TMPair.unpair.fst
    exact (check_print (h.b.comp hi) (h.p.comp hi) (fast_clog.comp (h.b.comp hi))
      (h.y.comp hi) (h.a.comp hi) (h.z.comp hi) (h.s.comp hi)).neg

theorem Addresses.fast (h : Addresses P) : Fast (fun t => (P t).width) := by
  have hh {f : ℕ → ℕ} (hf : Fast f) : Fast (fun t => flatWidth (L t) 0 (f t)) :=
    flatWidth_fast h.length (fast_const 0) hf
  exact max_fast (max_fast (hh (fast_const 1)) (hh (fast_const 2)))
    (max_fast (hh h.msb.direct.cost) (hh h.test.direct.cost))

theorem uniform (h : Addresses P) :
    Uniform parameters (fun t => (P t).width) (fun t => (P t).program) := by
  have h₁ : Family (fun _ : ℕ => first) :=
    ⟨print_const (fast_const true),print_const (fast_const true)⟩
  have h₂ : Family (fun t => (P t).mode) :=
    ⟨print_bit h.z,print_bit (h.z.comp TMPair.unpair.fst)⟩
  have hw := uniform_waves h.length h.fast h₁ h₂ h.msb (fun _ => constant _)
    (fun t => atom (P t).sel) (fun t => (P t).sign_good)
    (fun t => (P t).in₁) (fun t => (P t).in₂) (fun t => (P t).in₃)
  have hg := (gate_uniform h.length h.test.direct h.test.paired (fun t => (P t).test_good.neg)).2.1
  exact TMAdjoint.uniform_append hw (widen_uniform hg h.fast (fun t => (P t).in₄))

theorem uniform_inverse (h : Addresses P) :
    Uniform parameters (fun t => (P t).width) (fun t => dagger (P t).program) :=
  TMAdjoint.uniform_dagger (uniform h)

end Port

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Valid
section

/-! Calibration at precisely the widths and iteration count queried by the
printer, with the logical group count distinguished from the allocated table. -/

set_option autoImplicit false
set_option maxHeartbeats 225000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

namespace Request
open Fan.Request
open PaddedPhysical (countPower)
open HaarFinalParam (power)

open Hot.Actual (fast_clog)
open PulseRoute (widthN)
open Cell (head restSize execute spanAll)
open DigitalPulse.Arithmetic (Request)
variable {side : Bool} {Z : Request → ℤ}
variable {F : ∀ z, Circuit (M z+1)}

open DigitalPulse.Edge.Guard (Trace inverted)
variable {N : ℕ}

open DigitalPulse.Edge (fractional coefficient_plan denom)
open DigitalPulse.Arithmetic (work gain bankWord digits)
open DigitalPulse.Edge.Binary.Order (ordered tensor at_request cell)
open DigitalPulse.Edge.Guard (packetBits Solves)
open DigitalPulse.Edge.Echo.Local (trigger)
open RowMove.Matrix (inside extent good)
open PulseSlot (rowAccuracy callFactor)
open scoped Classical
variable {b q : ℕ}

def allowance (A a : ℝ) (z : ℕ) :=
  Real.exp (-(rate A a+1+callFactor a+2)*(level z:ℝ))
def error (A a : ℝ) (z : ℕ) := Real.exp (-rate A a*level z)

def accurate (A a : ℝ) (z : ℕ) (hL : 240 ≤ level z) (T : Circuit N) : Prop :=
  ∃ hw : packetBits (capacity z) (depth A a z) ≤ N, ∃ C : Circuit N,
    Solves (two z hL) hw C (allowance A a z) ∧
    ordered (tensor (capacity z) (depth A a z)) hw C = T

def guaranteed (Z : Request → ℤ) (A a : ℝ) (z : ℕ) (hL : 240 ≤ level z) (T : Circuit N) :=
  ∃ h : RowMove.Matrix.inside (limit z) (rank z) (capacity z) (depth A a z) ≤
      RowMove.Matrix.extent (limit z) (rank z) (capacity z) (rounds z) (depth A a z) (N+N),
    good Z (trigger T) (groups z) (room z hL) (two z hL) h (error A a z)

theorem calibrate (hZ : valid Z) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (z : ℕ) (H : PulseGrid.evolutionReady a (target A a) (level z))
    (hD : (dim z:ℝ) ≤ Real.exp (a*level z))
    (T : Circuit N) (hT : accurate A a z H.1 T) :
    guaranteed Z A a z H.1 T := by
  obtain ⟨hw,C,hC,rfl⟩ := hT
  have h₁ : 1 ≤ (level z:ℝ) := by exact_mod_cast (by have hh := H.1; omega : 1 ≤ level z)
  exact cell_for hZ (rate_pos ha hA) (PulseSlot.callFactor_two ha)
    h₁ H.2.2.2.1 (groups z) (show 0 < limit z from Nat.succ_pos _) (positive_rank z) (rounds_pos z)
    (room z H.1) (two z H.1) (capacity_le z H.1 ha hD) (rounds_le z h₁ ha)
    (digit_count A a z) C hw hC

end Request
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Registers
section

/-! A contiguous matrix and two little-endian addresses with a fresh real/imaginary coin and uniform signed-word sample. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

namespace Packed
open OriginalAlphabet.Hot.Actual (fast_clog)

abbrev w (b : ℕ) := Nat.clog 2 b
abbrev registers (b p : ℕ) := Binary.result b p + (w b+(w b+(1+p)))

def stage (b p : ℕ) (hp : 0 < p) : Port (registers b p) where
  b := b
  p := p
  a := Binary.result b p
  y := Binary.result b p+w b
  z := Binary.result b p+w b+w b
  s := Binary.result b p+w b+w b+1
  pos := hp
  table := Nat.le_add_right _ _
  xa := by unfold registers w; omega
  ya := by unfold registers w; omega
  sel := by unfold registers; omega
  draw := by unfold registers; omega

def digits (m k : ℕ) : Bits m := fun i => k.testBit i.val
def field (H : Block b p) (j : Fin (addresses b)) (i : Fin (addresses b)) (z : Bool)
    (u : Fin (2^p)) : Bits (registers b p) :=
  join (Binary.matrix H) (join (digits (w b) j.val)
    (join (digits (w b) i.val) (join (fun _ : Fin 1 => z) (digits p u.val))))

def read (s : Bits n) (k : ℕ) := if h : k < n then s ⟨k,h⟩ else false

theorem read_index (s : Bits n) (i : Fin n) : read s i.val = s i :=
  dif_pos i.isLt

theorem read_left (s : Bits n) (u : Bits m) (i : ℕ) (hi : i < n) :
    read (join s u) i = s ⟨i,hi⟩ :=
  (read_index _ (left n m ⟨i,hi⟩)).trans (join_left _ _ _)

theorem read_right (s : Bits n) (u : Bits m) (i : ℕ) (hi : i < m) :
    read (join s u) (n+i) = read u i :=
  (read_index _ (right n m ⟨i,hi⟩)).trans ((join_right _ _ _).trans
    (read_index u ⟨i,hi⟩).symm)

theorem reads (H : Block b p) (j i : Fin (addresses b)) (z : Bool) (u : Fin (2^p)) :
    let x := read (field H j i z u)
    let a := Binary.result b p
    packed H x ∧ Reads x a (w b) j.val ∧ Reads x (a+w b) (w b) i.val ∧
      x (a+w b+w b) = z ∧ Reads x (a+w b+w b+1) p u.val := by
  intro x a
  refine ⟨fun k => read_left _ _ _ k.isLt,?_,?_,?_,?_⟩
  · intro t ht
    unfold x field a
    rw [read_right _ _ _ (by omega),read_left _ _ _ ht]
    rfl
  · intro t ht
    unfold x field a
    rw [Nat.add_assoc,read_right _ _ _ (by omega),read_right _ _ _ (by omega),
      read_left _ _ _ ht]
    rfl
  · unfold x field a
    rw [Nat.add_assoc,read_right _ _ _ (by omega),read_right _ _ _ (by omega)]
    exact (read_right _ _ 0 (by omega)).trans (read_left _ _ 0 Nat.zero_lt_one)
  · intro t ht
    unfold x field a
    simp only [Nat.add_assoc]
    rw [read_right _ _ _ (by omega),read_right _ _ _ (by omega),read_right _ _ _ (by omega),
      read_right _ _ _ ht,read_index _ ⟨t,ht⟩]
    rfl

end Packed

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Norm
section

/-! No branchwise normalization is required by the physical row.
Its starting mass is the norm on the corresponding retained word label. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

open RowMove.Matrix (rowSize batch)
open DigitalPulse.Arithmetic (Request)
open Tape (attach)
open Cell (Rows tailState rowState)
variable {D N B q u : ℕ} {Z : Request → ℤ}
namespace Loss

open DigitalPulse.Edge (lossPart violation frac)
open RowMove.Matrix (sl inputs row good)
open PulseSlot (Slice)
open PulseCompact (packetPart packet_mass selected_mass)
open DigitalPulse.Arithmetic (register)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Tableaux (Word)
open scoped Classical _root_.Matrix
variable {δ t : ℝ} {p : ℕ}

theorem mass (x : Slice K D r (2*c) (ticks c)) (hx : x.actual)
    (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ B) (hb : 2 ≤ B) (N q : ℕ) :
    ‖inputs B q N hu hp x‖ = ‖x.target hr hb‖ := by
  have h := congrArg (fun y => ‖y‖) (RowMove.Loader.action x hx (axes r (2*c)) hu hp hr hb)
  rw [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,LinearIsometryEquiv.norm_map,
    LinearIsometry.norm_map,LinearIsometryEquiv.norm_map,SmallCycleControl.tagged,
    LinearIsometry.norm_map] at h
  unfold inputs
  rw [RowMove.Guarded.norm]
  exact h

theorem bound {α : Type} [Fintype α] {f : α → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∑ i, (f i)^2 ≤ δ^2) (i : α) : f i ≤ δ := by
  have hi : (f i)^2 ≤ ∑ j, (f j)^2 :=
    Finset.single_le_sum (f:=fun j => (f j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith

theorem unit [NeZero r] (x : Slice K D r (2*c) (ticks c)) (hx : x.actual)
    (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ B) (hb : 2 ≤ B) (N q : ℕ)
    (h : ∑ i, ‖x.values i‖^2 ≤ 1) : ‖inputs B q N hu hp x‖ ≤ 1 := by
  rw [mass x hx hu hp hr hb,Slice.target]
  have he := (packet_mass hr hb x.hn x.control x.values).trans_le h
  exact bound (f:=fun i => ‖packetPart hr hb x.hn x.control x.values i‖) zero_le_one
    (by rw [one_pow]; exact he) x.label

end Loss
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Sample All
section

/-! A binary paired key prints the complete signed-entry sampling circuit for every dimension and word precision, including all padding addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

namespace Packed
open OriginalAlphabet.Hot.Actual (fast_clog)

theorem sampled (hp : 0 < p) (H : Block b p) (j i : Fin (addresses b))
    (z : Bool) (u : Fin (2^p)) :
    let P := stage b p hp
    let d := field H j i z u
    let g := paddedPart H i.val j.val z
    run P.program (ReachPad P.pad (ket d)) =
      (phase z * sign g.msb) • P.marked d (!(passed g u)) := by
  intro P d g
  obtain ⟨hh,hj,hi,hz,hu⟩ := reads H j i z u
  have h := P.signed (H:=H) hh i j hi hj (u:=u) hu d (fun k => (read_index d k).symm)
  have he : read d P.z = z := hz
  rw [he] at h
  exact h

variable {B J : ℕ → ℕ}

theorem stage_fast (hb : Fast B) (hp : Fast J) (hj : ∀ t, 0 < J t) :
    Port.Addresses (fun t => stage (B t) (J t) (hj t)) := by
  have hm : Fast (fun t => Binary.result (B t) (J t)) :=
    nprod (nprod (fast_const 2) (nprod hb hb)) hp
  have hw := fast_clog.comp hb
  have hy := nplus hm hw
  have hz := nplus hy hw
  exact ⟨nplus hm (nplus hw (nplus hw (nplus (fast_const 1) hp))),
    hb,hp,hm,hy,hz,nplus hz (fast_const 1)⟩

def sample (k : ℕ) := stage (k.unpair.1+2) (k.unpair.2+3) (by omega)
def sampleWidth (k : ℕ) := (sample k).width
def sampler (k : ℕ) : Circuit (sampleWidth k) := (sample k).program

theorem generated :
    Fast sampleWidth ∧ Uniform parameters sampleWidth sampler ∧
    Uniform parameters sampleWidth (fun k => dagger (sampler k)) := by
  have h : Port.Addresses sample := stage_fast (nplus TMPair.unpair.fst (fast_const 2))
    (nplus TMPair.unpair.snd (fast_const 3)) (fun k => by omega)
  exact ⟨h.fast,Port.uniform h,Port.uniform_inverse h⟩

end Packed

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Loss
section

/-! At every nonviolating sample, including empty slices, the emitted row
approximately implements the selected tensor action and bypasses overflow. -/

set_option autoImplicit false
set_option maxHeartbeats 190000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

open RowMove.Matrix (rowSize batch)
open DigitalPulse.Arithmetic (Request)
open Tape (attach)
open Cell (Rows tailState rowState)
variable {D N B q u : ℕ} {Z : Request → ℤ}
namespace Loss

open DigitalPulse.Edge (lossPart violation frac)
open RowMove.Matrix (sl inputs row good)
open PulseSlot (Slice)
open PulseCompact (packetPart packet_mass selected_mass tensor)
open DigitalPulse.Arithmetic (register)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Tableaux (Word)
open scoped Classical _root_.Matrix
variable {δ t : ℝ} {p : ℕ}

def evolve (B : ℕ) (P : HaarPulse.Pulse p r) (a : Fin p) (t : ℝ) (v : Point p r)
    (x : Slice K D r κ τ) : Slice K D r κ τ :=
  {x with values := if B^2 < x.n then x.values else tensor x.n P a t v *ᵥ x.values}

theorem normed (B : ℕ) (P : HaarPulse.Pulse p r) (a : Fin p) (t : ℝ) (v : Point p r)
    (x : Slice K D r κ τ) :
    ∑ i, ‖(evolve B P a t v x).values i‖^2 = ∑ i, ‖x.values i‖^2 :=
  selected_mass P a B t v x.values

theorem actual (B : ℕ) (P : HaarPulse.Pulse p r) (a : Fin p) (t : ℝ) (v : Point p r)
    (x : Slice K D r κ τ) (hx : x.actual) : (evolve B P a t v x).actual := hx

theorem loss_bound {I J : Type} [Fintype I] [Fintype J] (f l : J → ℂ) (w : I → ℝ)
    (hδ : 0 ≤ δ) (hf : ∑ i, ‖f i‖^2 ≤ 1) (hz : l = 0)
    (h : ∑ i, (w i)^2 ≤ (∑ i, ‖f i‖^2)*δ^2 + 4*(∑ i, ‖l i‖^2)) (i : I) : w i ≤ δ := by
  have hle : (∑ i, ‖f i‖^2)*δ^2 ≤ δ^2 := mul_le_of_le_one_left (sq_nonneg _) hf
  subst l
  simp only [Pi.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,
    mul_zero,add_zero] at h
  exact bound hδ (h.trans hle) i

theorem single [NeZero r] {F : Circuit (N+1)} {hr : 2*r ≤ B} {hb : 2 ≤ B}
    {h : RowMove.Matrix.inside K r B c ≤ RowMove.Matrix.extent K r B q c N}
    (hw : good Z F p hr hb h δ) (hg : ∃ j : ℕ, p = 2^j) (hδ : 0 ≤ δ)
    (hu : 2*r ≤ u) (hp : 0 < u) (a : Fin p) (dual : Bool) (y : PulseChoice)
    (ht : |t| ≤ 1) (z : Axis p r → ZMod (2^(2*c))) (v : Point p r) (hv : v ∈ box z)
    (hn : n ≤ K) (hd : n < D) (f : Word n (2*r) → ℂ) (i : Option (Word n (2*r)))
    (h₁ : ∑ i, ‖f i‖^2 ≤ 1)
    (he : 0 < n → v ∉ violation hr (chosen r hg dual y) q (frac (2*c) (ticks c)) t a) :
    let R := DigitalPulse.Arithmetic.register a dual y n (clockWord (ticks c) t) z
    let w := if B^2 < n then f else PulseCompact.tensor n (chosen r hg dual y) a t v *ᵥ f
    ‖run (row Z K D u r B q c F) (inputs B q N hu hp (sl hn hd R f i)) -
      inputs B q N hu hp (sl hn hd R w i)‖ ≤ δ := by
  let P := chosen r hg dual y
  let w := if B^2 < n then f else tensor n P a t v *ᵥ f
  have hc := RowMove.Matrix.transfer hw hg hu hp hn hd a dual y ht z v hv f w rfl
  have hz : lossPart hr P q (frac (2*c) (ticks c)) t a v f = 0 := by
    change 0 < n → v ∉ violation hr P q (frac (2*c) (ticks c)) t a at he
    unfold lossPart
    split
    · rename_i h
      exact if_neg (fun hn => he hn h)
    rfl
  dsimp only at hc
  have hh := loss_bound f _ _ hδ h₁ hz hc i
  dsimp only [w,P] at hh
  dsimp only
  exact hh

end Loss
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Bank
section

/-! A data word may sit at any offset, with arbitrary earlier registers and later ancillas untouched. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

structure Window (n m : ℕ) where
  a : ℕ
  bound : a + m ≤ n
  pos : 0 < m

namespace Window
variable (W : Window n m)

def atBit (i : Fin m) : Fin n := ⟨W.a+i.val, by have := W.bound; omega⟩

theorem inj : Function.Injective W.atBit := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

def first (t : ℕ) (i : Fin m) := left n (m+t) (W.atBit i)
def second (n t : ℕ) (i : Fin m) := right n (m+t) (left m t i)
theorem apart (t : ℕ) (i j : Fin m) : W.first t i ≠ second n t j :=
  separate _ _ _ _

structure Bank (W : Window n m) where
  bits : Bits m → Bits n
  data : ∀ u i, bits u (W.atBit i) = u i
  fixed : ∀ u v i, (∀ j, i ≠ W.atBit j) → bits u i = bits v i

namespace Bank
variable {W : Window n m} (C : W.Bank)

theorem bits_inj : Function.Injective C.bits := by
  intro x y h
  funext i
  rw [← C.data x,← C.data y,h]

def raw (u v : Bits m) (z : Bits t) := join (C.bits u) (join v z)

theorem raw_left (u v : Bits m) (z : Bits t) (i : Fin m) :
    C.raw u v z (W.first t i) = u i := by
  rw [raw,first,join_left,C.data]

theorem raw_right (u v : Bits m) (z : Bits t) (i : Fin m) :
    C.raw u v z (second n t i) = v i := by
  rw [raw,second,join_right,join_left]

theorem raw_ext {x : Bits (n+(m+t))} (u v : Bits m) (z : Bits t)
    (ha : ∀ i, x (W.first t i) = u i)
    (hb : ∀ i, x (second n t i) = v i)
    (hc : ∀ i, (∀ j, i ≠ W.first t j) → (∀ j, i ≠ second n t j) →
      x i = C.raw (zeros _) (zeros _) z i) :
    x = C.raw u v z := by
  apply bits_ext
  · intro i
    by_cases h : ∃ j, i = W.atBit j
    · obtain ⟨j,rfl⟩ := h
      exact (ha j).trans (C.raw_left _ _ _ _).symm
    rw [hc _ (fun j he => h ⟨j,left_inj _ _ he⟩) (fun _ => separate _ _ _ _)]
    rw [raw,raw,join_left,join_left]
    exact C.fixed _ _ _ (not_exists.mp h)
  · have h : (fun i => x (right n (m+t) i)) = join v z := by
      apply bits_ext
      · intro i
        exact (hb i).trans (join_left _ _ _).symm
      intro i
      rw [hc _ (fun _ => (separate _ _ _ _).symm)
        (fun j he => separate _ _ j i (right_inj _ _ he.symm)),raw,join_right,join_right,join_right]
    exact fun i => (congrFun h i).trans (join_right _ _ _).symm

end Bank
end Window

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Branch
section

/-! The clock word and sampled data in the row are exactly the encoded values
from the selected physical branch. -/

set_option autoImplicit false
set_option maxHeartbeats 215000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

open RowMove.Matrix (rowSize batch)
open DigitalPulse.Arithmetic (Request)
open Tape (attach)
open Cell (Rows tailState rowState)
variable {D N B q u : ℕ} {Z : Request → ℤ}
namespace Loss

open DigitalPulse.Edge (lossPart violation frac)
open RowMove.Matrix (sl inputs row good)
open PulseSlot (Slice)
open PulseCompact (packetPart packet_mass selected_mass)
open DigitalPulse.Arithmetic (register)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Tableaux (Word)
open scoped Classical _root_.Matrix
variable {δ t : ℝ} {p : ℕ}

open Active (stamp)
variable {F : Circuit (N+1)}

def wave (c : ℕ) (dual : Bool) (y : PulseChoice) (t : ℝ) := header dual y (clockWord (ticks c) t)

def observed (a : Fin g → Fin p) (z : Axis p r → ZMod (2^(2*c))) :=
  fun i => samples z (a i)

def update (B : ℕ) (P : HaarPulse.Pulse p r) (a : Fin g → Fin p) (t : ℝ) (v : Point p r)
    (x : Rows g K D r c) : Rows g K D r c :=
  fun i => evolve B P (a i) t v (x i)

theorem relabel_input {C : Circuit N} {α : Type} (f : α → Space N)
    {x x' y y' : α} (h : ‖run C (f x) - f y‖ ≤ δ) (hx : x = x') (hy : y = y') :
    ‖run C (f x') - f y'‖ ≤ δ := by rw [← hx,← hy]; exact h

theorem branch [NeZero r] {hr : 2*r ≤ B} {hb : 2 ≤ B}
    {h : RowMove.Matrix.inside K r B c ≤ RowMove.Matrix.extent K r B q c N}
    (hw : good Z F p hr hb h δ) (hg : ∃ j : ℕ, p = 2^j) (hδ : 0 ≤ δ)
    (hu : 2*r ≤ u) (hp : 0 < u) (a : Fin g → Fin p) (dual : Bool) (y : PulseChoice)
    (ht : |t| ≤ 1) (z : Axis p r → ZMod (2^(2*c))) (v : Point p r) (hv : v ∈ box z)
    (x : Rows g K D r c) (i : Fin g) (h₁ : ∑ j, ‖(x i).values j‖^2 ≤ 1)
    (he : 0 < (x i).n →
      v ∉ violation hr (chosen r hg dual y) q (frac (2*c) (ticks c)) t (a i)) :
    let J := stamp (wave c dual y t) (observed a z)
    let w := update B (chosen r hg dual y) a t v x
    ‖run (row Z K D u r B q c F) (inputs B q N hu hp (J x i)) -
      inputs B q N hu hp (J w i)‖ ≤ δ := by
  have hs := single hw hg hδ hu hp (a i) dual y ht z v hv (x i).hn (x i).hd
    (x i).values (x i).label h₁ he
  dsimp only at hs
  dsimp only
  refine relabel_input (C:=row Z K D u r B q c F)
    (inputs (K:=K) (d:=D) (c:=c) B q N hu hp) hs ?_ ?_
  · rfl
  · rfl

end Loss
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Bank Swap
section

/-! Any external Boolean test stable under data replacement can control a clean exchange with the freshly drawn address. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

namespace Window.Bank
variable {W : Window n m} (C : W.Bank)

theorem raw_fixed (u v : Bits m) (z : Bits t) (i : Fin (n+(m+t)))
    (ha : ∀ j, i ≠ W.first t j) (hb : ∀ j, i ≠ second n t j) :
    C.raw u v z i = C.raw (zeros _) (zeros _) z i := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin (m+t) ≃ _).surjective i
  cases j with
  | inl j =>
    change join _ _ (left _ _ j) = join _ _ (left _ _ j)
    rw [join_left,join_left]
    exact C.fixed _ _ _ (fun k e => ha k (congrArg (left _ _) e))
  | inr j =>
    obtain ⟨k,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin t ≃ _).surjective j
    cases k with
    | inl k => exact (hb k rfl).elim
    | inr k =>
      change join _ _ (right n _ (right m _ k)) = join _ _ (right n _ (right m _ k))
      rw [join_right,join_right,join_right,join_right]

def middle (k : ℕ) (u v : Bits m) (z : Bits t) (f : Bool) :=
  C.raw (partialSwap k u v f) (partialSwap k v u f) z

theorem middle_step (k : ℕ) (hk : k < m) (u v : Bits m) (z : Bits t) (f : Bool) :
    changeBits (C.middle k u v z f) (W.first t (wire W.pos k)) (second n t (wire W.pos k)) f =
      C.middle (k+1) u v z f := by
  let i : Fin m := ⟨k,hk⟩
  have he : wire W.pos k = i := Fin.ext (min_eq_left (by omega))
  rw [he]
  cases f
  · have he (k : ℕ) (u v : Bits m) : partialSwap k u v false = u := by
      funext j; simp [partialSwap]
    simp only [changeBits,Bool.false_eq_true,if_false,middle,he]
  apply C.raw_ext
  · intro j
    by_cases hj : j = i
    · subst j
      simp [middle,changeBits,W.apart t i i,raw_right,partialSwap,i]
    have hne : W.first t j ≠ W.first t i := fun h => hj (W.inj (left_inj _ _ h))
    have hval : j.val ≠ k := fun h => hj (Fin.ext h)
    have h₁ : j.val < k+1 ↔ j.val < k := by omega
    simp [middle,changeBits,W.apart t j i,hne,raw_left,partialSwap,h₁]
  · intro j
    by_cases hj : j = i
    · subst j
      simp [middle,changeBits,raw_left,partialSwap,i]
    have hne : second n t j ≠ second n t i := fun h => hj (left_inj _ _ (right_inj _ _ h))
    have hval : j.val ≠ k := fun h => hj (Fin.ext h)
    have h₁ : j.val < k+1 ↔ j.val < k := by omega
    simp [middle,changeBits,(W.apart t i j).symm,hne,raw_right,partialSwap,h₁]
  · intro j ha hb
    simp only [changeBits,if_true,Function.update_of_ne (ha i),Function.update_of_ne (hb i)]
    exact C.raw_fixed _ _ _ _ ha hb

end Window.Bank

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Groups
section

/-! A simultaneous error estimate for all the literal protected rows at the
same signed time, with the spectator labels and overflow branch retained. -/

set_option autoImplicit false
set_option maxHeartbeats 215000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

open RowMove.Matrix (rowSize batch)
open DigitalPulse.Arithmetic (Request)
open Tape (attach)
open Cell (Rows tailState rowState)
variable {D N B q u : ℕ} {Z : Request → ℤ}
namespace Loss

open DigitalPulse.Edge (lossPart violation frac)
open RowMove.Matrix (sl inputs row good)
open PulseSlot (Slice)
open PulseCompact (packetPart packet_mass selected_mass)
open DigitalPulse.Arithmetic (register)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Tableaux (Word)
open scoped Classical _root_.Matrix
variable {δ t : ℝ} {p : ℕ}

open Active (stamp)
variable {F : Circuit (N+1)}

theorem simultaneous (Z : Request → ℤ) (B q : ℕ) (F : Circuit (N+1))
    (hu : 2*r ≤ u) (hp : 0 < u) (x y : Rows g K D r c)
    (hx : ∀ i, ‖inputs B q N hu hp (x i)‖ ≤ 1)
    (hy : ∀ i, ‖inputs B q N hu hp (y i)‖ ≤ 1)
    (he : ∀ i, ‖run (row Z K D u r B q c F) (inputs B q N hu hp (x i)) -
       inputs B q N hu hp (y i)‖ ≤ δ) :
    let C : Circuit (g*rowSize K D u r B q c N) := batch Z g K D u r B q c F
    ‖run C (rowState N B q hu hp x) - rowState N B q hu hp y‖ ≤ g*δ := by
  have hh := RowMove.Matrix.all_rows (K:=K) (d:=D) (u:=u) (r:=r) (b:=B) (q:=q)
    (c:=c) Z F (fun i => inputs B q N hu hp (x i)) (fun i => inputs B q N hu hp (y i))
    hx hy he
  unfold rowState
  exact hh.1

theorem ready [NeZero r] (hr : 2*r ≤ B) (hb : 2 ≤ B)
    (hu : 2*r ≤ u) (hp : 0 < u) (N q : ℕ)
    (v : Header (ticks c)) (b : Fin g → Planes r (2*c)) (x : Rows g K D r c)
    (h : ∀ i, ∑ j, ‖(x i).values j‖^2 ≤ 1) (i : Fin g) :
    ‖inputs B q N hu hp (stamp v b x i)‖ ≤ 1 := by
  apply unit _ (Active.actual v b x i) hu hp hr hb N q
  exact h i

theorem updated (B : ℕ) (P : HaarPulse.Pulse p r) (a : Fin g → Fin p) (t : ℝ) (v : Point p r)
    (x : Rows g K D r c) (h : ∀ i, ∑ j, ‖(x i).values j‖^2 ≤ 1) :
    ∀ i, ∑ j, ‖(update B P a t v x i).values j‖^2 ≤ 1 :=
  fun i => (normed B P (a i) t v (x i)).trans_le (h i)

theorem all [NeZero r] {hr : 2*r ≤ B} {hb : 2 ≤ B}
    {h : RowMove.Matrix.inside K r B c ≤ RowMove.Matrix.extent K r B q c N}
    (hw : good Z F p hr hb h δ) (hg : ∃ j : ℕ, p = 2^j) (hδ : 0 ≤ δ)
    (hu : 2*r ≤ u) (hp : 0 < u) (a : Fin g → Fin p) (dual : Bool) (y : PulseChoice)
    (ht : |t| ≤ 1) (z : Axis p r → ZMod (2^(2*c))) (v : Point p r) (hv : v ∈ box z)
    (x : Rows g K D r c) (h₁ : ∀ i, ∑ j, ‖(x i).values j‖^2 ≤ 1)
    (he : ∀ i, 0 < (x i).n →
      v ∉ violation hr (chosen r hg dual y) q (frac (2*c) (ticks c)) t (a i)) :
    let J := stamp (wave c dual y t) (observed a z)
    let w := update B (chosen r hg dual y) a t v x
    let C : Circuit (g*rowSize K D u r B q c N) := batch Z g K D u r B q c F
    ‖run C (rowState N B q hu hp (J x)) - rowState N B q hu hp (J w)‖ ≤ g*δ := by
  dsimp only
  have hx := ready hr hb hu hp N q (wave c dual y t) (observed a z) x h₁
  have hy := ready hr hb hu hp N q (wave c dual y t) (observed a z)
    (update B (chosen r hg dual y) a t v x) (updated B (chosen r hg dual y) a t v x h₁)
  have hb' (i : Fin g) := branch hw hg hδ hu hp a dual y ht z v hv x i (h₁ i) (he i)
  dsimp only at hb'
  exact simultaneous Z B q F hu hp _ _ hx hy hb'

end Loss
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Bank Gate
section

/-! A reversible word exchange shares its scratch across all wires. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

namespace Window.Bank
variable {W : Window n m} (C : W.Bank)

def move (W : Window n m) (h : Good (n+(m+t)) E) (k : ℕ) :=
  switch h (W.first t (wire W.pos k)) (second n t (wire W.pos k)) (W.apart _ _ _)

def exchange (W : Window n m) (h : Good (n+(m+t)) E) :=
  (List.range m).flatMap (move W h)

theorem cost (W : Window n m) (h : Good (n+(m+t)) E) :
    (exchange W h).length ≤ m*(24*E.cost+9) := by
  have hs (k : ℕ) : ((List.range k).flatMap (move W h)).length ≤ k*(24*E.cost+9) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ,List.flatMap_append,List.length_append,List.flatMap_singleton,Nat.succ_mul]
      exact Nat.add_le_add ih (switch_cost _ _ _ _)
  exact hs m

theorem run_exchange (h : Good (n+(m+t)) E) (u v : Bits m) (z : Bits t) (f : Bool)
    (hs : ∀ a b, E.test (read (C.raw a b z)) = f) :
    run (exchange W h) (ReachPad (fits _ E) (ket (C.raw u v z))) =
      ReachPad (fits _ E) (ket (if f then C.raw v u z else C.raw u v z)) := by
  let r := fun k => C.middle k u v z f
  have hr (k : ℕ) : E.test (read (r k)) = f := hs _ _
  have hstep (k : ℕ) (hk : k < m) :
      run (move W h k) (ReachPad (fits _ E) (ket (r k))) =
        ReachPad (fits _ E) (ket (r (k+1))) := by
    have hc : changeBits (r k) (W.first t (wire W.pos k)) (second n t (wire W.pos k))
        (E.test (read (r k))) = r (k+1) := by
      rw [hr]; exact C.middle_step _ hk _ _ _ _
    rw [move,switch_run (x:=read (r k)) (v:=read (r (k+1))) h _ _ _ _
      (fun i => (read_index _ _).symm) (by rw [hc]; exact fun i => (read_index _ _).symm)
      ((hr _).trans (hr _).symm),hc]
  have main (k : ℕ) (hk : k ≤ m) :
      run ((List.range k).flatMap (move W h)) (ReachPad (fits _ E) (ket (C.raw u v z))) =
        ReachPad (fits _ E) (ket (r k)) := by
    induction k with
    | zero =>
      have hh (x y : Bits m) : partialSwap 0 x y f = x := by funext i; simp [partialSwap]
      unfold r middle
      rw [hh,hh]
      rfl
    | succ k ih =>
      rw [List.range_succ,List.flatMap_append,run_append,ih (by omega),List.flatMap_singleton]
      exact hstep k hk
  have he (x y : Bits m) : partialSwap m x y f = if f then y else x := by
    funext i
    cases f <;> simp [partialSwap,i.isLt]
  rw [exchange,main m le_rfl]
  unfold r middle
  rw [he,he]
  cases f <;> rfl

end Window.Bank

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Both
section

/-! Error in both directions for the compiled pulse on joint data, including
the literal supplied endpoint register, samples and cleared work regions. -/

set_option autoImplicit false
set_option maxHeartbeats 215000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

open RowMove.Matrix (rowSize batch)
open DigitalPulse.Arithmetic (Request)
open Tape (attach)
open Cell (Rows tailState rowState)
variable {D N B q u : ℕ} {Z : Request → ℤ}
namespace Loss

open DigitalPulse.Edge (lossPart violation frac)
open RowMove.Matrix (sl inputs row good)
open PulseSlot (Slice)
open PulseCompact (packetPart packet_mass selected_mass)
open DigitalPulse.Arithmetic (register)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Tableaux (Word)
open scoped Classical _root_.Matrix
variable {δ t : ℝ} {p : ℕ}

open Active (stamp)
variable {F : Circuit (N+1)}

theorem both (U : Circuit m) (x y : Space m) (v : Space n) (s : ℝ)
    (he : ‖run U x-y‖ = ‖v‖*s) (hs : s ≤ δ) :
    ‖run U x-y‖ ≤ ‖v‖*δ ∧ ‖run (dagger U) y-x‖ ≤ ‖v‖*δ := by
  have h := he.trans_le (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
  refine ⟨h,?_⟩
  rw [run_dagger,← LinearIsometryEquiv.norm_map (run U) (_-_),
    map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact h

theorem applied [NeZero r] {hr : 2*r ≤ B} {hb : 2 ≤ B}
    {h : RowMove.Matrix.inside K r B c ≤ RowMove.Matrix.extent K r B q c N}
    (hw : good Z F p hr hb h δ) (hg : ∃ j : ℕ, p = 2^j) (hδ : 0 ≤ δ)
    (hu : 2*r ≤ u) (hp : 0 < u) (a : Fin g → Fin p) (dual : Bool) (y : PulseChoice)
    (ht : |t| ≤ 1) (z : Axis p r → ZMod (2^(2*c))) (v : Point p r) (hv : v ∈ box z)
    (x : Rows g K D r c) (h₁ : ∀ i, ∑ j, ‖(x i).values j‖^2 ≤ 1)
    (he : ∀ i, 0 < (x i).n →
      v ∉ violation hr (chosen r hg dual y) q (frac (2*c) (ticks c)) t (a i))
    {U : Circuit (Active.extent m n g K D u r B q c N)}
    {X : Space (m+n*span c)}
    (hU : Active.Law Z m n g K D u r B q c F U X (wave c dual y t)) :
    let w := update B (chosen r hg dual y) a t v x
    let inp := Active.input m n g r c (observed a z) X
    let s := attach inp (tailState N B q hu hp x)
    let s' := attach inp (tailState N B q hu hp w)
    ‖run U s-s'‖ ≤ ‖inp‖*(g*δ) ∧ ‖run (dagger U) s'-s‖ ≤ ‖inp‖*(g*δ) := by
  have h₀ := hU hu hp (observed a z) x (update B (chosen r hg dual y) a t v x)
  have h₂ := all hw hg hδ hu hp a dual y ht z v hv x h₁ he
  dsimp only at h₀ h₂ ⊢
  exact both U _ _ _ _ h₀ h₂

end Loss
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Bank TM
section

/-! Uniformity for a bounded loop of controlled swaps uses a single address calculation on a nested binary key. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

def Direct (F : ℕ → Expr) := ∀ {i : ℕ → ℕ}, Fast i → Printable (fun q => F (i q))

namespace Direct
variable {G H : ℕ → Expr} {J : ℕ → ℕ}

theorem family (h : Direct G) : Family G := ⟨h fast_id,h TMPair.unpair.fst⟩
theorem comp (h : Direct G) (hj : Fast J) : Direct (fun q => G (J q)) :=
  fun hi => h (hj.comp hi)
theorem neg (h : Direct G) : Direct (fun q => Tests.neg (G q)) := fun hi => (h hi).neg
theorem meet (h : Direct G) (g : Direct H) : Direct (fun q => Tests.meet (G q) (H q)) :=
  fun hi => (h hi).meet (g hi)
theorem either (h : Direct G) (g : Direct H) : Direct (fun q => Tests.either (G q) (H q)) :=
  fun hi => (h hi).either (g hi)
theorem atom (h : Fast J) : Direct (fun q => bit (J q)) := fun hi => print_bit (h.comp hi)
theorem constant (v : Bool) : Direct (fun _ => const v) := fun _ => print_const (fast_const v)

end Direct

namespace Window.Bank

theorem floor_cost (W : Window n m) (h : Good (n+(m+t)) E) :
    m ≤ (exchange W h).length := by
  have hs (k : ℕ) : k ≤ ((List.range k).flatMap (move W h)).length := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [List.range_succ,List.flatMap_append,List.length_append,List.flatMap_singleton]
      apply Nat.add_le_add ih
      rw [move,switch,List.length_append,List.length_append]
      have := (gate_cost h).1
      omega
  exact hs m

variable {L M T : ℕ → ℕ} {U : ∀ q, Window (L q) (M q)} {G : ℕ → Expr}

theorem uniform (hn : Fast L) (hm : Fast M) (ht : Fast T)
    (ha : Fast (fun q => (U q).a)) (hg : Direct G)
    (h : ∀ q, Good (L q+(M q+T q)) (G q)) :
    Uniform parameters (fun q => room (L q+(M q+T q)) (G q))
      (fun q => exchange (U q) (h q)) := by
  have hw := nplus hn (nplus hm ht)
  have hh := flatWidth_fast hw (fast_const 0) hg.family.direct.cost
  refine uniform_range (fun q j => move (U q) (h q) j) hh hm (fun q => floor_cost _ _) ?_
  have hi := TMPair.unpair.fst
  have he := Binary.clip_fast (hm.comp hi) TMPair.unpair.snd
  exact uniform_switch (a:=fun z => (U z.unpair.1).first (T z.unpair.1)
      (wire (U z.unpair.1).pos z.unpair.2))
    (b:=fun z => second _ (T z.unpair.1) (wire (U z.unpair.1).pos z.unpair.2))
    (hw.comp hi) (Direct.family (hg.comp hi)) (nplus (ha.comp hi) he)
    (nplus (hn.comp hi) he) (fun z => h z.unpair.1) (fun _ => apart _ _ _ _)

end Window.Bank

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Series
section

/-! Chronological visits to the same tape. The time digit is the slowest
counter, followed by the outer factor, repetition, and G.1 pulse. -/

set_option autoImplicit false
set_option maxHeartbeats 205000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

def repeats (A a : ℝ) (x : Input) :=
  repetitions (All.L (Tape.request x)) (PulseAddress.accuracy (Tape.inner A) a+1) a

def size (A C a : ℝ) (dual : Bool) (x : Input) :=
  Tape.index A C a dual x * repeats A a x

def lookup (t N j : ℕ) := j / t / N * t + j % t

def atTime (A C a : ℝ) (dual : Bool) (x : Input) (j : ℕ) : Fin (Tape.index A C a dual x) :=
  SignalCopy.loc (Port.positive A C a dual x)
    (lookup (PulseAddress.total (All.L (Tape.request x))) (repeats A a x) j)

def number {d o N t : ℕ} (h : Fin d) (u : Fin o) (n : Fin N) (i : Fin t) :=
  ((h.val*o+u.val)*N+n.val)*t+i.val

theorem number_lt {d o N t : ℕ} (h : Fin d) (u : Fin o) (n : Fin N) (i : Fin t) :
    number h u n i < d*(o*t)*N := by
  have hh := All.block_lt (All.block_lt (All.block_lt h.isLt u.isLt) n.isLt) i.isLt
  rw [show d*o*N*t = d*(o*t)*N by ring] at hh
  exact hh

theorem exact_lookup {d o N t : ℕ} (h : Fin d) (u : Fin o) (n : Fin N) (i : Fin t) :
    lookup t N (number h u n i) = h.val*(o*t)+(u.val*t+i.val) := by
  rw [lookup,number,All.block_div _ i.isLt,All.block_div _ n.isLt,
    Nat.mul_add_mod_of_lt i.isLt]
  ring

theorem numbered (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)))
    (n : Fin (repeats A a x)) (i : Fin (PulseAddress.total (All.L (Tape.request x)))) :
    number h u n i < size A C a dual x ∧
      atTime A C a dual x (number h u n i) = All.address h u i := by
  constructor
  · unfold size Tape.index All.cells
    rw [All.stride_eq]
    exact number_lt h u n i
  apply Fin.ext
  rw [atTime,SignalCopy.loc,exact_lookup]
  have hv := (All.address h u i).isLt
  have hv' : (All.address h u i).val ≤ Tape.index A C a dual x-1 := by
    change (All.address h u i).val < Tape.index A C a dual x at hv
    omega
  simp only [All.address,All.stride_eq] at hv' ⊢
  exact min_eq_left hv'

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Draw
section

/-! A uniform binary transform on fresh qubits prepares a normalized sum over any bijective decoding of the sample space. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open UniformDigitCoin (join_eq)
namespace Draw

def weight (t : ℕ) := ((Real.sqrt 2:ℂ)^t)⁻¹

theorem weight_sq (t : ℕ) : star (weight t) * weight t = ((2:ℂ)^t)⁻¹ := by
  have he : (Real.sqrt 2:ℂ)*(Real.sqrt 2:ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp only [weight,star_inv₀,star_pow,Complex.star_def,Complex.conj_ofReal,
    ← mul_inv,← mul_pow,he]

theorem ket_delta (x y : Bits n) :
    ⟪ket x,ket y⟫_ℂ = if x = y then 1 else 0 := by
  change ⟪ExactThree.ket x,ket y⟫_ℂ = _
  rw [ExactThree.ket_inner,ket,EuclideanSpace.single,PiLp.single_apply]

theorem digits_inj (m : ℕ) :
    Function.Injective (fun x : Fin (2^m) => digits m x.val) := by
  intro x y h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · exact congrFun h ⟨i,hi⟩
  have hm : 2^m ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,
    Nat.div_eq_of_lt (x.isLt.trans_le hm),Nat.div_eq_of_lt (y.isLt.trans_le hm)]

def bits (m : ℕ) : Fin (2^m) ≃ Bits m :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨digits_inj m,by simp [Bits]⟩)

def prepare (n t : ℕ) := PulseCompact.beside n (BinaryQFT.transform t)

theorem prepare_cost (n t : ℕ) : (prepare n t).length ≤ t^2+t := by
  rw [prepare,PulseCompact.beside,place_length]
  exact BinaryQFT.transform_cost _

theorem uniform {L T : ℕ → ℕ} (hn : Fast L) (ht : Fast T) :
    Uniform parameters (fun q => L q+T q) (fun q => prepare (L q) (T q)) :=
  carry_uniform (uniform_reindex SmallEraseTM.uniform_binary ht) hn

theorem prepared {α : Type} [Fintype α] (e : α ≃ Bits t) (a : Bits n) :
    run (prepare n t) (ReachPad (Nat.le_add_right n t) (ket a)) =
      weight t • ∑ i : α, ket (join a (e i)) := by
  rw [ReachPad_add,NandCompiler.clean_ket,Equiv.sum_comp e (fun y => ket (join a y))]
  let P := turn (flat n t)
  have ht (x : Bits t) : slot P a (ket x) = ket (join a x) := by
    rw [slot_ket]
    unfold P
    rw [pack_turn]
    rfl
  have hk (y : Bits t) :
      run (BinaryQFT.transform t) (ket (zeros t)) y = weight t := by
    have h := BinaryQFT.transform_entry (zeros t) y
    rw [SmallErase.number_empty,Errors.kernel,Errors.phase] at h
    simp only [Nat.cast_zero,mul_zero,zero_mul,zero_div,Complex.exp_zero,one_div] at h
    exact h
  rw [← ht,prepare,PulseCompact.beside,slot_run,← NandCompiler.expand
    (run (BinaryQFT.transform t) (ket (zeros t)))]
  unfold P at ht
  simp only [map_sum,map_smul,hk,Finset.smul_sum,ht]

end Draw

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Visits
section

/-! Reindexing and copying from the same header tape at every execution. -/

set_option autoImplicit false
set_option maxHeartbeats 205000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

def steps (A C a : ℝ) (dual : Bool) (z : ℕ) := size A C a dual (Fan.Request.input z)
def readAt (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  atTime A C a dual (Fan.Request.input z.unpair.1) z.unpair.2

theorem repeat_fast (A a : ℝ) : Fast (repeats A a) :=
  (PulseAddress.fast_rounds (Tape.inner A) a).comp (All.L_fast.comp Tape.request_fast)

theorem steps_fast (A C a : ℝ) (dual : Bool) : Fast (steps A C a dual) :=
  fmul (Fan.Request.count_fast A C a dual) ((repeat_fast A a).comp input_fast)

theorem read_fast (A C a : ℝ) (dual : Bool) :
    Fast (fun z => (readAt A C a dual z).val) := by
  have h := TMPair.unpair.fst
  have ht := PulseAddress.fast_total.comp (Fan.Request.level_fast.comp h)
  have hn := (repeat_fast A a).comp (input_fast.comp h)
  have hi := TMPair.unpair.snd
  have hl := fadd (fmul (fdiv (fdiv hi ht) hn) ht) (fmod hi ht)
  have hc := RawShuffle.difference ((Fan.Request.count_fast A C a dual).comp h) (fast_const 1)
  change Fast (fun z : ℕ => min
    (lookup (PulseAddress.total (Fan.Request.level z.unpair.1)) (repeats A a (Fan.Request.input z.unpair.1))
      z.unpair.2) (Fan.Request.count A C a dual z.unpair.1-1))
  simp only [min_def]
  exact A2TM.choose (EffectiveLibraryBinary.nat_le.comp (hl.pair hc)) hl hc

def feed (A C a : ℝ) (dual : Bool) (V : ∀ x, Circuit (Port.size A C a dual x))
    (z i : ℕ) : Circuit (Request.total A C a dual z) :=
  board (m:=prefixSize A C a dual z) (depth A a z) (planesPerRow A a z) (slots_pos z)
    (atTime A C a dual (Fan.Request.input z) i) (V (Fan.Request.input z))

theorem feed_uniform (hv : Generation.Uniform GridPrinter.Request.parameters _ V) :
    Generation.Uniform parameters _ (indexed (feed A C a dual V)) := by
  have h := TMPair.unpair.fst
  have hg := slots_fast.comp h
  have hr := (planes_fast A a).comp h
  have hf := Fan.launch_uniform (fun z : ℕ => slots_pos z.unpair.1)
    (fun z : ℕ => bits_pos A a z.unpair.1) (readAt A C a dual)
    ((prefix_fast A C a dual).comp h) ((Fan.Request.count_fast A C a dual).comp h)
    hg ((bits_fast A a).comp h) hr (read_fast A C a dual)
    (V:=fun z => V (Fan.Request.input z.unpair.1)) (pull (input_fast.comp h) hv)
  exact launch_uniform ((Request.lead_fast A C a dual).comp h) hg
    ((depth_fast A a).comp h) hr (fun z => slots_pos z.unpair.1) hf

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Project
section

/-! Exact clean projections of genuine reversible gates, valid on every superposition including pre-existing garbage. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open UniformDigitCoin (join_eq)
namespace Draw

def Projects (h : n ≤ N) (U : Circuit N) (f : Bits n → ℂ) :=
  ∀ (x : Bits n) (ψ : Space n), ⟪ReachPad h (ket x),run U (ReachPad h ψ)⟫_ℂ = f x * ψ x

theorem from_kets (h : n ≤ N) (U : Circuit N) (f : Bits n → ℂ)
    (hU : ∀ x y, ⟪ReachPad h (ket x),run U (ReachPad h (ket y))⟫_ℂ =
      if x = y then f y else 0) :
    Projects h U f := by
  intro x ψ
  conv_lhs => rw [← NandCompiler.expand ψ]
  simp only [map_sum,map_smul,inner_sum,inner_smul_right,hU]
  simp [mul_ite,mul_comm]

def mask (E : Expr) (b : Bits n) : ℂ := if E.test (read b) then 0 else 1

theorem mark (h : Good n E) (u : room n E ≤ N) (w : n ≤ N) :
    Projects w (widen u (gate h)) (mask E) := by
  apply from_kets
  intro x y
  rw [← ReachPad_comp (fits n E) u,← ReachPad_comp (fits n E) u,widen_run,
    LinearIsometry.inner_map_map,ReachPad_add,NandCompiler.clean_ket,NandCompiler.clean_ket,
    gate_blank h (read y) y (fun i => (read_index _ _).symm),ket_delta]
  simp only [join_eq]
  have ht : zeros (1+scratchSize 0 E.cost) ≠ label E.cost true := by
    intro h
    have he := congrFun h (tailBit E.cost)
    simp [zeros,label] at he
  cases he : E.test (read y) <;> simp [mask,he,ht,label_false]

theorem spread (ψ : Space n) (a : Bits n) (b : Bits t) :
    run (prepare n t) (ReachPad (Nat.le_add_right n t) ψ) (join a b) =
      weight t * ψ a := by
  rw [← ExactThree.ket_inner]
  conv_lhs => rw [← NandCompiler.expand ψ]
  change ⟪ket (join a b),_⟫_ℂ = _
  simp only [map_sum,map_smul,prepared (Equiv.refl _),inner_sum,inner_smul_right,
    Equiv.refl_apply,ket_delta,join_eq]
  simp [ite_and,mul_comm]

end Draw

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Loop
section

/-! Printing, tracing and charging every full visit, with the same matrices,
working tape and tensor stream used in each encounter. -/

set_option autoImplicit false
set_option maxHeartbeats 205000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

open Request (capacity_fast labels_fast alphabet_fast rounds_fast rounds_pos)

def step (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) (F : Circuit (N+1)) (i : ℕ) :
    Circuit (countWires A C a dual side z N) :=
  Cell.execute Z (base A C a dual z) (slots z) (limit z) (labels side z) (alphabet z)
    (rank z) (capacity z) (Request.rounds z) (depth A a z) (feed A C a dual V z i) F

theorem printed (side : Bool) (hZ : Fast Z) (hm : Fast M)
    (hv : Generation.Uniform GridPrinter.Request.parameters _ V)
    (hf : Generation.Uniform parameters _ F) :
    Generation.Uniform parameters _
      (indexed (fun z => step Z A C a dual side V z (F z))) := by
  have h := TMPair.unpair.fst
  exact (Cell.generated hZ ((Request.base_fast A C a dual).comp h)
    (slots_fast.comp h) (fun z => slots_pos z.unpair.1) (limit_fast.comp h)
    (D:=fun z => labels side z.unpair.1) (U:=fun z => alphabet z.unpair.1)
    ((labels_fast side).comp h) (alphabet_fast.comp h)
    (rank_fast.comp h) (capacity_fast.comp h) ((depth_fast A a).comp h) (hm.comp h)
    (Request.rounds_fast.comp h) (fun z => Request.rounds_pos z.unpair.1)
    (V:=fun z => feed A C a dual V z.unpair.1 z.unpair.2)
    (F:=fun z => F z.unpair.1) (feed_uniform hv) (uniform_reindex (C:=F) hf h)).2.1

theorem lower (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) (F : Circuit (N+1)) (i : ℕ) :
    1 ≤ (step Z A C a dual side V z F i).length := by
  unfold step
  erw [Cell.price]
  have hh : 1 ≤ Cell.head (rank z) (depth A a z) := by unfold Cell.head span; omega
  have hg := Nat.mul_le_mul (slots_pos z)
    (show 1 ≤ 2*Cell.head (rank z) (depth A a z) by omega)
  rw [Nat.one_mul] at hg
  have hs := Nat.mul_le_mul_left (slots z) (Nat.le_add_left (2*Cell.head (rank z) (depth A a z))
    (2*(RowMove.Loader.circuit (limit z) (labels side z) (alphabet z) (rank z)
      (capacity z) (2*depth A a z) (ticks (depth A a z))).length +
      2*(SmallUniform.compareDigit (limit z+(capacity z)^2) ((capacity z)^2+1)).length +
      2*(DigitalPulse.Edge.Binary.Requests.loader Z (DigitalPulse.Edge.Binary.Requests.index
        (rank z) (capacity z) (Request.rounds z) (depth A a z))).length))
  exact ((hg.trans hs).trans (Nat.le_add_right _ _)).trans (Nat.le_add_left _ _)

theorem expand_length {w : ℕ} (D : ℕ → Circuit w) (n : ℕ) (h : ∀ i, 1 ≤ (D i).length) :
    n ≤ ((List.range n).flatMap D).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append]
    exact Nat.add_le_add ih (h n)

def circuitList (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) (F : Circuit (N+1)) :=
  (List.range (steps A C a dual z)).flatMap (step Z A C a dual side V z F)

theorem uniform (side : Bool) (hZ : Fast Z) (hm : Fast M)
    (hv : Generation.Uniform GridPrinter.Request.parameters _ V)
    (hf : Generation.Uniform parameters _ F) :
    let W := fun z => countWires A C a dual side z (M z)
    let U := fun z => circuitList Z A C a dual side V z (F z)
    Fast W ∧ Generation.Uniform parameters W U ∧
      Generation.Uniform parameters W (fun z => dagger (U z)) := by
  have hw := (Request.program side hZ hm hv hf).1
  have hu := uniform_range (fun z => step Z A C a dual side V z (F z)) hw
    (steps_fast A C a dual) (fun z => expand_length _ _ (lower Z A C a dual side V z (F z)))
    (printed side hZ hm hv hf)
  exact ⟨hw,hu,TMAdjoint.uniform_dagger hu⟩

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Compress
section

/-! Preparing fresh draws, marking, reversing the selected exchange and unpreparing gives a coherent arithmetic mean. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open UniformDigitCoin (join_eq)
namespace Draw

def start (h : n+t ≤ N) := widen h (prepare n t)
def finish (h : n+t ≤ N) (A B : Circuit N) :=
  start h ++ A ++ dagger B ++ dagger (start h)

theorem start_run (h : n+t ≤ N) (w : n ≤ N) (ψ : Space n) :
    run (start h) (ReachPad w ψ) =
      ReachPad h (run (prepare n t) (ReachPad (Nat.le_add_right n t) ψ)) := by
  rw [← ReachPad_comp (Nat.le_add_right n t) h,start,widen_run]

theorem adjoint (U : Circuit N) (x y : Space N) :
    ⟪x,run (dagger U) y⟫_ℂ = ⟪run U x,y⟫_ℂ := by
  rw [run_dagger,← LinearIsometryEquiv.inner_map_map (run U) x ((run U).symm y),
    LinearIsometryEquiv.apply_symm_apply]

theorem compression {α : Type} [Fintype α] (e : α ≃ Bits t) (h : n+t ≤ N)
    (w : n ≤ N) (A B : Circuit N) (f : Bits (n+t) → ℂ) (hA : Projects h A f)
    (y : Bits n) (a : α → Bits n) (r : α → Bits t)
    (hB : ∀ i, run B (ReachPad h (ket (join y (e i)))) =
      ReachPad h (ket (join (a i) (r i)))) (ψ : Space n) :
    ⟪ReachPad w (ket y),run (finish h A B) (ReachPad w ψ)⟫_ℂ =
      ((2:ℂ)^t)⁻¹ * ∑ i, f (join (a i) (r i)) * ψ (a i) := by
  rw [finish,run_append,run_append,run_append,adjoint,adjoint,start_run h w,start_run h w,
    prepared e]
  simp only [map_sum,map_smul,hB,inner_smul_left,sum_inner,hA _ _,spread]
  rw [← weight_sq]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by simp only [starRingEnd_apply]; ring)

theorem finish_cost (h : n+t ≤ N) (A B : Circuit N) :
    (finish h A B).length ≤ 2*(t^2+t)+A.length+B.length := by
  have := prepare_cost n t
  simp only [finish,start,List.length_append,dagger_cost,widen_length]
  omega

theorem printer {L T W : ℕ → ℕ} {A B : ∀ q, Circuit (W q)}
    (hl : Fast L) (ht : Fast T) (hw : Fast W) (h : ∀ q, L q+T q ≤ W q)
    (ha : Uniform parameters W A) (hb : Uniform parameters W B) :
    Uniform parameters W (fun q => finish (h q) (A q) (B q)) := by
  have hs := widen_uniform (uniform hl ht) hw h
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append
    (TMAdjoint.uniform_append hs ha) (TMAdjoint.uniform_dagger hb)) (TMAdjoint.uniform_dagger hs)

end Draw

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Counts
section

/-! The multiplicity and price of the emitted guarded tensor invocations. -/

set_option autoImplicit false
set_option maxHeartbeats 205000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

theorem trace_range {T : Circuit m} {D : ℕ → Circuit n}
    (h : ∀ i, Trace T (D i) q) (k : ℕ) :
    Trace T ((List.range k).flatMap D) (k*q) := by
  induction k with
  | zero => rw [Nat.zero_mul]; exact .empty
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,Nat.succ_mul]
    exact .join ih (h k)

theorem fixed (D : ℕ → Circuit n) (k : ℕ) (h : ∀ i, (D i).length = q) :
    ((List.range k).flatMap D).length = k*q := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,Nat.succ_mul,
      List.length_append,h,ih]

def uses (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  steps A C a dual z * (slots z * Request.rounds z)

theorem visits (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) (F : Circuit (N+1)) :
    Trace F (circuitList Z A C a dual side V z F) (uses A C a dual z) := by
  refine trace_range (D:=step Z A C a dual side V z F) (fun i => ?_) _
  exact Cell.calls Z (base A C a dual z) (slots z) (limit z) (labels side z) (alphabet z)
    (rank z) (capacity z) (Request.rounds z) (depth A a z) (feed A C a dual V z i) F

theorem feed_equal (A C a : ℝ) (dual : Bool) (V : ∀ x, Circuit (Port.size A C a dual x))
    (z i : ℕ) : (feed A C a dual V z i).length = (drive A C a dual V z).length := by
  rw [Request.length_eq]
  let j := atTime A C a dual (Fan.Request.input z) i
  let U := Fan.launch (m:=prefixSize A C a dual z) (planesPerRow A a z)
    (slots_pos z) (bits_pos A a z) j (V (Fan.Request.input z))
  have h := ClockLift.length (m:=Request.lead A C a dual z) (c:=depth A a z)
    (r:=planesPerRow A a z) (slots_pos z) U
  have hh := Fan.cost (m:=prefixSize A C a dual z) (planesPerRow A a z)
    (slots_pos z) (bits_pos A a z) j (V (Fan.Request.input z))
  exact h.trans (congrArg (· + slots z*(span (ticks (depth A a z))+planesPerRow A a z)) hh)

theorem same_size (Z : Request → ℤ) (p g K D u r b q c : ℕ)
    (V W : Circuit (p+g*Cell.head r c)) (F : Circuit (N+1)) (he : V.length = W.length) :
    (Cell.execute Z p g K D u r b q c V F).length =
      (Cell.execute Z p g K D u r b q c W F).length := by
  rw [Cell.price,Cell.price,he]

theorem price (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) (F : Circuit (N+1)) :
    (circuitList Z A C a dual side V z F).length =
      steps A C a dual z * (circuit Z A C a dual side V z F).length := by
  refine fixed _ _ (fun i => ?_)
  exact same_size Z (base A C a dual z) (slots z) (limit z) (labels side z) (alphabet z)
    (rank z) (capacity z) (Request.rounds z) (depth A a z) (feed A C a dual V z i)
    (drive A C a dual V z) F (feed_equal A C a dual V z i)

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Focus
section

/-! A layer samples one signed matrix transition iff its prefix condition holds. Each step uses a fresh sample and a bounded work register. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

theorem Good.weaken (h : Good n E) (w : n ≤ N) : Good N E :=
  ⟨h.positive,fun _ hs => h.safe _ (w.trans hs),
    fun _ hs v x hv => h.correct _ (w.trans hs) v x (fun i hi => hv i (hi.trans_le w))⟩

theorem Good.agree (h : Good n E) (he : ∀ i < n, x i = v i) : E.test x = E.test v := by
  obtain ⟨u,hu,hr⟩ := execute (h.safe n le_rfl) x
  exact (h.correct _ le_rfl _ _ hu hr).symm.trans
    (h.correct _ le_rfl _ _ (fun i hi => (hu i hi).trans (he i hi)) hr)

theorem Good.append (h : Good n E) (a : Bits n) (d : Bits t) :
    E.test (read (join a d)) = E.test (read a) :=
  h.agree fun i hi => (read_left _ _ _ hi).trans (read_index _ ⟨i,hi⟩).symm

structure Focus (n b p : ℕ) where
  loc : Window n (w b)
  table : Binary.result b p ≤ n
  pos : 0 < p
  active : Expr
  test : Good n active

namespace Focus
variable (C : Focus n b p)

abbrev sample (b p : ℕ) := w b+(1+p)
abbrev raw (n b p : ℕ) := n+sample b p

def port : Port (raw n b p) where
  b := b
  p := p
  a := C.loc.a
  y := n
  z := n+w b
  s := n+w b+1
  pos := C.pos
  table := C.table.trans (Nat.le_add_right _ _)
  xa := C.loc.bound.trans (Nat.le_add_right _ _)
  ya := by unfold raw sample w; omega
  sel := by unfold raw sample; omega
  draw := by unfold raw sample; omega

def mode := meet C.active C.port.mode
def signed := meet C.active C.port.msb
def reject := meet C.active (neg C.port.test)

theorem ok : Good (raw n b p) C.active := C.test.weaken (Nat.le_add_right _ _)
theorem mode_ok : Good (raw n b p) C.mode := C.ok.meet (atom C.port.sel)
theorem signed_ok : Good (raw n b p) C.signed := C.ok.meet C.port.sign_good
theorem reject_ok : Good (raw n b p) C.reject := C.ok.meet C.port.test_good.neg

def space := 3 + C.active.cost + C.mode.cost + C.signed.cost + C.reject.cost
def width := raw n b p + C.space

theorem first : room (raw n b p) C.active ≤ C.width := by
  unfold room flatWidth scratchSize width space; omega
theorem second : room (raw n b p) C.mode ≤ C.width := by
  unfold room flatWidth scratchSize width space; omega
theorem third : room (raw n b p) C.signed ≤ C.width := by
  unfold room flatWidth scratchSize width space; omega
theorem fourth : room (raw n b p) C.reject ≤ C.width := by
  unfold room flatWidth scratchSize width space; omega
theorem cover : raw n b p ≤ C.width := Nat.le_add_right _ _
theorem pad : n ≤ C.width := (Nat.le_add_right _ _).trans C.cover

def prepare := waves C.ok C.mode_ok C.signed_ok C.first C.second C.third ++
  widen C.fourth (gate C.reject_ok)
def turn := widen C.first (Window.Bank.exchange C.loc C.ok)
def circuit := Draw.finish C.cover C.prepare C.turn

end Focus

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Selected
section

/-! A common time table witnesses all visits and all input states.
The selected pulse labels are computed from the actual header address. -/

set_option autoImplicit false
set_option maxHeartbeats 205000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

open Loss (wave observed update)
open Cell (Rows tailState)
open Tape (attach)
variable {s : Fin (Tape.index A C a dual x) → ℝ}

def pick (A C a : ℝ) (dual : Bool) (x : Input) (j : Fin (Tape.index A C a dual x)) :=
  let L := All.L (Tape.request x)
  PulseAddress.choice L (All.slot (Tape.outer A a) a dual (Tape.request x) j.val %
    PulseAddress.total L)

theorem pick_eq (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)))
    (i : Fin (PulseAddress.total (All.L (Tape.request x)))) :
    pick A C a dual x (All.address h u i) =
      PulseAddress.choice (All.L (Tape.request x)) i.val := by
  dsimp only [pick]
  rw [(All.unpack h u i).2,Nat.mul_add_mod_of_lt i.isLt]

def duration (A C a : ℝ) (dual : Bool) (x : Input) (s : Fin (Tape.index A C a dual x) → ℝ)
    (t : Bits (Timed.clock A C x)) (j : ℕ) :=
  Select.take A C a dual x t s (atTime A C a dual x j)

def label (A C a : ℝ) (dual : Bool) (x : Input) (j : ℕ) :=
  pick A C a dual x (atTime A C a dual x j)

theorem primary (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)))
    (n : Fin (repeats A a x)) (i : Fin (PulseAddress.total (All.L (Tape.request x))))
    (s : Fin (Tape.index A C a dual x) → ℝ) (t : Bits (Timed.clock A C x)) :
    label A C a dual x (number h u n i) = PulseAddress.choice (All.L (Tape.request x)) i.val ∧
    duration A C a dual x s t (number h u n i) =
      (if t (Select.pin (Timed.precision A C x) h.val) then s (All.address h u i) else 0) := by
  rw [label,duration,(numbered h u n i).2,pick_eq,Select.taken]
  exact ⟨rfl,rfl⟩

theorem addressed (Z : Request → ℤ) (K D u r B q : ℕ) (hg : 1 ≤ g)
    {hL : 240 ≤ L} {hj : j ≤ d} {V : Circuit (Port.size A C a dual (k,l,L,d,j))}
    {s : Fin (Tape.index A C a dual (k,l,L,d,j)) → ℝ}
    (hv : Fan.delivers A C a dual flip k l hL hj s V)
    (hr : Commands.Records A C a dual (k,l,L,d,j) s)
    (hs : Select.Controls A C a dual (k,l,L,d,j) s)
    (t : Bits (Timed.clock A C (k,l,L,d,j))) (v : State k l j d)
    (i : Fin (Tape.index A C a dual (k,l,L,d,j))) (F : Circuit (N+1)) :
    let x := (k,l,L,d,j)
    let m := Commands.size A C a dual x
    let n := Tape.index A C a dual x
    let c := Tape.depth A a x
    let w := Select.take A C a dual x t s i
    |w| ≤ 1 ∧ Active.Law Z m n g K D u r B q c F
      (Active.runAt Z m n g K D u r B q c hg i V F)
      (Fan.raw A C a dual hj t v) (wave c dual (pick A C a dual x i) w) := by
  obtain ⟨h,o,j₀,rfl⟩ := All.decode (A:=A) (C:=C) (R:=Tape.outer A a) (a:=a)
    (dual:=dual) (x:=Tape.request (k,l,L,d,j)) i
  refine ⟨(hs t h o j₀).1,?_⟩
  have hh := Active.command Z K D u r B q hg hv hr hs t v h o j₀ F
  dsimp only [Active.long] at hh ⊢
  rw [PulseAddress.trace_choice dual _ j₀.isLt] at hh
  rw [pick_eq]
  exact hh

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Focus Action
section

/-! Entry phases, rejection and the reversible exchange have exact clean matrix elements on arbitrary input states. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Focus
variable (C : Focus n b p)

def spectrum (d : Bits (raw n b p)) : ℂ :=
  let x := read d
  if C.active.test x then
    phase (x C.port.z) * (if C.port.test.test x then sign (C.port.msb.test x) else 0)
  else 1

theorem project : Projects C.cover C.prepare C.spectrum := by
  apply Draw.from_kets
  intro x y
  rw [prepare,run_append,waves_run _ _ _ _ _ _ C.cover y
    (x:=read y) (fun i => (read_index _ i).symm),map_smul,inner_smul_right,
    Draw.mark C.reject_ok C.fourth C.cover x (ket y)]
  have he : ket y x = if x = y then 1 else 0 := by
    rw [ket,EuclideanSpace.single,PiLp.single_apply]
  rw [he]
  change amplitude _ (C.active.test _ && read y C.port.z)
    (C.active.test _ && C.port.msb.test _) * _ = _
  rw [amplitude_eq]
  unfold spectrum mask
  simp only [reject,meet,neg]
  cases ha : C.active.test (read y) <;> cases hb : C.port.test.test (read y) <;>
    by_cases hx : x = y <;> simp [hx,ha,hb]

variable (R : C.loc.Bank)

theorem turn_run (u v : Bits (w b)) (z : Bits (1+p)) (f : Bool)
    (hs : ∀ a, C.active.test (read (R.bits a)) = f) :
    run C.turn (ReachPad C.cover (ket (R.raw u v z))) =
      ReachPad C.cover (ket (if f then R.raw v u z else R.raw u v z)) := by
  rw [turn,← ReachPad_comp (fits _ _) C.first,widen_run,
    R.run_exchange _ _ _ _ f (fun x y => (C.test.append _ _).trans (hs _)),ReachPad_comp]

theorem inactive (u : Bits (w b)) (d : Bits (sample b p))
    (hf : C.active.test (read (R.bits u)) = false) :
    C.spectrum (join (R.bits u) d) = 1 := by
  unfold spectrum
  simp only [C.test.append,hf,Bool.false_eq_true,if_false]

end Focus

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Trajectory
section

/-! The data tails evolve under the ordered product, with all scratch and
address registers returned at every step. -/

set_option autoImplicit false
set_option maxHeartbeats 205000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

open Loss (wave observed update)
open Cell (Rows tailState)
open Tape (attach)
variable {s : Fin (Tape.index A C a dual x) → ℝ}

open DigitalPulse.Edge (violation frac)
open RowMove.Matrix (good)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped Classical _root_.Matrix
variable {δ : ℝ}

theorem range_error (M : ℕ → Circuit n) (f : ℕ → Space n) (w : ℝ) (k : ℕ)
    (h : ∀ i < k, ‖run (M i) (f i)-f (i+1)‖ ≤ w) :
    ‖run ((List.range k).flatMap M) (f 0)-f k‖ ≤ (k:ℝ)*w := by
  induction k with
  | zero =>
    change ‖f 0-f 0‖ ≤ _
    simp
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,run_append]
    simp only [← dist_eq_norm] at ih h ⊢
    refine (dist_triangle _ (run (M k) (f k)) _).trans ?_
    simp only [dist_eq_norm] at ih h ⊢
    rw [← map_sub,LinearIsometryEquiv.norm_map,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih (fun i hi => h i (by omega))) (h k (by omega))

theorem opposite {U : Circuit n} {x y : Space n} (h : ‖run U x-y‖ ≤ δ) :
    ‖run (dagger U) y-x‖ ≤ δ := by
  rw [run_dagger,← LinearIsometryEquiv.norm_map (run U) (_-_),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact h

noncomputable def walk (B : ℕ) (hg : ∃ j : ℕ, p = 2^j) (a : Fin g → Fin p) (dual : Bool)
    (y : ℕ → PulseChoice) (t : ℕ → ℝ) (v : Point p r) (x : Rows g K D r c) :
    ℕ → Rows g K D r c
  | 0 => x
  | i+1 => update B (chosen r hg dual (y i)) a (t i) v (walk B hg a dual y t v x i)

theorem mass (B : ℕ) (hg : ∃ j : ℕ, p = 2^j) (a : Fin g → Fin p) (dual : Bool)
    (y : ℕ → PulseChoice) (t : ℕ → ℝ) (v : Point p r) (x : Rows g K D r c)
    (h₁ : ∀ i, ∑ j, ‖(x i).values j‖^2 ≤ 1) (k : ℕ) :
    ∀ i, ∑ j, ‖(walk B hg a dual y t v x k i).values j‖^2 ≤ 1 := by
  induction k with
  | zero => exact h₁
  | succ k ih => exact Loss.updated B (chosen r hg dual (y k)) a (t k) v _ ih

theorem occupied (B : ℕ) (hg : ∃ j : ℕ, p = 2^j) (a : Fin g → Fin p) (dual : Bool)
    (y : ℕ → PulseChoice) (t : ℕ → ℝ) (v : Point p r) (x : Rows g K D r c)
    (i : Fin g) (k : ℕ) : (walk B hg a dual y t v x k i).n = (x i).n := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Focus Draw
section

/-! The address, real or imaginary component and comparison integer are independent uniform draws. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Focus
variable (C : Focus n b p)

abbrev Draws (b p : ℕ) := Fin (addresses b) × Bool × Fin (2^p)
def tail (z : Bool) (r : Fin (2^p)) := join (fun _ : Fin 1 => z) (digits p r.val)
def draw (u : Draws b p) : Bits (sample b p) :=
  join (digits (w b) u.1.val) (tail u.2.1 u.2.2)

theorem injective (b p : ℕ) : Function.Injective (draw (b:=b) (p:=p)) := by
  rintro ⟨i,z,r⟩ ⟨j,v,s⟩ he
  have hh := (UniformDigitCoin.join_eq _ _ _ _).mp he
  have hx : i = j := Draw.digits_inj (w b) hh.1
  have hy := (UniformDigitCoin.join_eq _ _ _ _).mp hh.2
  have hz : z = v := congrFun hy.1 0
  have hr : r = s := Draw.digits_inj p hy.2
  rw [hx,hz,hr]

def sampleSpace (b p : ℕ) : Draws b p ≃ Bits (sample b p) :=
  Equiv.ofBijective draw ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨injective b p,by simp [Bits,sample,addresses,w,pow_add]; exact Fintype.card_fin _⟩)

variable (R : C.loc.Bank)
def base (j : Fin (addresses b)) := R.bits (digits (w b) j.val)
def point (j i : Fin (addresses b)) (z : Bool) (r : Fin (2^p)) :=
  join (C.base R j) (draw (b:=b) (p:=p) (i,z,r))

theorem data (u : Bits (w b)) (t : Bits s) (i : Fin (w b)) :
    read (join (R.bits u) t) (C.loc.a+i.val) = u i :=
  (read_left _ _ _ (C.loc.atBit i).isLt).trans (R.data u i)

theorem ready {H : Block b p} (h : ∀ u, packed H (read (R.bits u)))
    (j i : Fin (addresses b)) (z : Bool) (r : Fin (2^p)) :
    let x := read (C.point R j i z r)
    packed H x ∧ Reads x C.loc.a (w b) j.val ∧ Reads x n (w b) i.val ∧
      x (n+w b) = z ∧ Reads x (n+w b+1) p r.val := by
  intro x
  refine ⟨?_,fun k hk => C.data R _ _ ⟨k,hk⟩,?_,?_,?_⟩
  · intro i
    have hi := i.isLt.trans_le C.table
    unfold x point
    rw [read_left _ _ _ hi,← read_index (C.base R j) ⟨i.val,hi⟩]
    exact h _ i
  · intro k hk
    unfold x point draw
    rw [read_right _ _ _ (by unfold sample; omega),read_left _ _ _ hk]
    rfl
  · unfold x point draw tail
    rw [read_right _ _ _ (by unfold sample; omega)]
    exact (read_right _ _ 0 (by omega)).trans (read_left _ _ 0 Nat.zero_lt_one)
  · intro k hk
    unfold x point draw tail
    simp only [Nat.add_assoc]
    rw [read_right _ _ _ (by unfold sample; omega),read_right _ _ _ (by omega),read_right _ _ _ hk,
      read_index _ ⟨k,hk⟩]
    rfl

end Focus

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Propagate
section

/-! Deterministic evolution of the printed list on any fixed assigned
groups, including the opposite direction via the literal adjoint. -/

set_option autoImplicit false
set_option maxHeartbeats 205000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

open Loss (wave observed update)
open Cell (Rows tailState)
open Tape (attach)
variable {s : Fin (Tape.index A C a dual x) → ℝ}

open DigitalPulse.Edge (violation frac)
open RowMove.Matrix (good)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped Classical _root_.Matrix
variable {δ : ℝ}

def controls (Z : Request → ℤ) (m n g K D u r B q c : ℕ) (F : Circuit (N+1))
    (U : ℕ → Circuit (Active.extent m n g K D u r B q c N))
    (X : Space (m+n*span c)) (dual : Bool) (y : ℕ → PulseChoice) (t : ℕ → ℝ) :=
  ∀ i, |t i| ≤ 1 ∧ Active.Law Z m n g K D u r B q c F (U i) X (wave c dual (y i) (t i))

def bound (m n g K D u r B q c N : ℕ)
    (U : Circuit (Active.extent m n g K D u r B q c N))
    (X : Space (m+n*span c)) (dual : Bool) (y : ℕ → PulseChoice) (t : ℕ → ℝ)
    (k p : ℕ) (hr : 2*r ≤ B) (δ : ℝ) : Prop :=
  ∀ (hg : ∃ j : ℕ, p = 2^j) (hu : 2*r ≤ u) (hp : 0 < u) (a : Fin g → Fin p)
    (z : Axis p r → ZMod (2^(2*c))) (v : Point p r), v ∈ box z →
    ∀ x : Rows g K D r c, (∀ i, ∑ j, ‖(x i).values j‖^2 ≤ 1) →
    (∀ j < k, ∀ i, 0 < (x i).n →
      v ∉ violation hr (chosen r hg dual (y j)) q (frac (2*c) (ticks c)) (t j) (a i)) →
    let inp := Active.input m n g r c (observed a z) X
    let f := fun i => attach inp (tailState N B q hu hp (walk B hg a dual y t v x i))
    let ε := k*(‖inp‖*(g*δ))
    ‖run U (f 0)-f k‖ ≤ ε ∧ ‖run (dagger U) (f k)-f 0‖ ≤ ε

theorem propagate [NeZero r] {hr : 2*r ≤ B} {hb : 2 ≤ B}
    {h : RowMove.Matrix.inside K r B c ≤ RowMove.Matrix.extent K r B q c N}
    {F : Circuit (N+1)} (hw : good Z F p hr hb h δ) (hδ : 0 ≤ δ)
    {U : ℕ → Circuit (Active.extent m n g K D u r B q c N)}
    {X : Space (m+n*span c)} {y : ℕ → PulseChoice} {t : ℕ → ℝ}
    (hU : controls Z m n g K D u r B q c F U X dual y t) (k : ℕ) :
    bound m n g K D u r B q c N ((List.range k).flatMap U) X dual y t k p hr δ := by
  intro hg hu hp a z v hv x h₁ he inp f ε
  have hi (j : ℕ) (hj : j < k) :
      ‖run (U j) (f j) - f (j+1)‖ ≤ ‖inp‖*(g*δ) := by
    have ho (i : Fin g) (hn : 0 < (walk B hg a dual y t v x j i).n) :=
      he j hj i (hn.trans_eq (occupied B hg a dual y t v x i j))
    have h₂ := Loss.applied hw hg hδ hu hp a dual (y j) (hU j).1 z v hv
      (walk B hg a dual y t v x j) (mass B hg a dual y t v x h₁ j) ho (hU j).2
    exact h₂.1
  have hh := range_error U f _ k hi
  exact ⟨hh,opposite hh⟩

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Focus Mean
section

/-! Padded addresses contribute zero in the active branch, even if the remaining registers are arbitrary. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Focus
variable (C : Focus n b p)

variable (R : C.loc.Bank)

def cell (H : Block b p) (i j : Fin (addresses b)) (z : Bool) (r : Fin (2^p)) :=
  phase z * take (paddedPart H i.val j.val z) r

def mean (H : Block b p) (i j : Fin (addresses b)) :=
  ((2:ℂ)^sample b p)⁻¹ * ∑ z : Bool, ∑ r, cell H i j z r

theorem mean_valid (H : Block b p) (i j : Fin b) :
    mean H (address i) (address j) = localMean H i j := by
  have he : (2:ℂ)^sample b p = (addresses b:ℂ)*2*2^p := by
    simp only [sample,w,addresses,Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_one,mul_assoc]
  rw [mean,he]
  have hp (z : Bool) : paddedPart H (address i).val (address j).val z = part H i j z := by
    unfold paddedPart address
    dsimp only
    rw [dif_pos i.isLt,dif_pos j.isLt]
  simp only [cell,hp]
  rfl

theorem mean_bad (H : Block b p) (i j : Fin (addresses b)) (hi : ¬ i.val < b ∨ ¬ j.val < b) :
    mean H i j = 0 := by
  have h0 (z : Bool) : paddedPart H i.val j.val z = 0 := by
    unfold paddedPart
    split_ifs <;> first | rfl | omega
  simp [mean,cell,h0,take,passed]

theorem sum_valid (H : Block b p) (i : Fin b) (g : Fin (addresses b) → ℂ) :
    (∑ j, mean H (address i) j * g j) =
      ∑ j : Fin b, localMean H i j * g (address j) := by
  let e : Fin b ↪ Fin (addresses b) := ⟨address,address_injective _⟩
  have ht (j : Fin (addresses b)) (hj : j ∈ Finset.univ) (he : j ∉ Finset.univ.map e) :
      mean H (address i) j * g j = 0 := by
    have hb : ¬ j.val < b := fun h => he (Finset.mem_map.mpr ⟨⟨j.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩)
    rw [mean_bad _ _ _ (Or.inr hb),zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ _) ht,Finset.sum_map]
  exact Finset.sum_congr rfl (fun j _ => congrArg (· * _) (mean_valid H i j))

theorem spectrum_active {H : Block b p} (hh : ∀ u, packed H (read (R.bits u)))
    (ha : ∀ u, C.active.test (read (R.bits u)) = true)
    (j i : Fin (addresses b)) (z : Bool) (r : Fin (2^p)) :
    C.spectrum (C.point R j i z r) = cell H i j z r := by
  obtain ⟨hp,hj,hi,hz,hr⟩ := C.ready R hh j i z r
  let x := read (C.point R j i z r)
  have h₁ : C.active.test x = true := (C.test.append _ _).trans (ha _)
  have h₂ : x C.port.z = z := hz
  have h : C.port.test.test x = passed (paddedPart H i.val j.val (x C.port.z)) r ∧
      C.port.msb.test x = (paddedPart H i.val j.val (x C.port.z)).msb :=
    sample_action hp C.port.z i j hi hj (u:=r) hr C.pos
  unfold spectrum
  dsimp only
  unfold x at h h₁ h₂
  rw [h₁,if_pos rfl,h.1,h.2,h₂]
  rfl

end Focus

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Sound
section

/-! The chronological circuit on every actual physical endpoint and every
retained time input. All observations share a single prepared command table. -/

set_option autoImplicit false
set_option maxHeartbeats 205000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

open Loss (wave observed update)
open Cell (Rows tailState)
open Tape (attach)
variable {s : Fin (Tape.index A C a dual x) → ℝ}

open DigitalPulse.Edge (violation frac)
open RowMove.Matrix (good)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped Classical _root_.Matrix
variable {δ : ℝ}

def block (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (x : Input)
    (g K D u r B q : ℕ) (F : Circuit (N+1)) (hg : 1 ≤ g)
    (V : Circuit (Port.size A C a dual x)) (j : ℕ) :=
  Active.device Z A C a dual x g K D u r B q F hg (atTime A C a dual x j) V

def list (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (x : Input)
    (g K D u r B q : ℕ) (F : Circuit (N+1)) (hg : 1 ≤ g)
    (V : Circuit (Port.size A C a dual x)) :=
  (List.range (size A C a dual x)).flatMap (block Z A C a dual x g K D u r B q F hg V)

def Sound (A C a : ℝ) (dual flip : Bool) (k l : ℕ) (hL : 240 ≤ L) (hj : j ≤ d)
    (g K D u r B q p N : ℕ) (hr : 2*r ≤ B) (δ : ℝ)
    (V : Circuit (Port.size A C a dual (k,l,L,d,j)))
    (U : Circuit (Active.width A C a dual (k,l,L,d,j) g K D u r B q N)) : Prop :=
  let x := (k,l,L,d,j)
  ∃ s : Fin (Tape.index A C a dual x) → ℝ,
    Select.Controls A C a dual x s ∧ Commands.Records A C a dual x s ∧
    Fan.delivers A C a dual flip k l hL hj s V ∧
    ∀ (t : Bits (Timed.clock A C x)) (v : State k l j d),
      bound (Commands.size A C a dual x) (Tape.index A C a dual x)
        g K D u r B q (Tape.depth A a x) N U (Fan.raw A C a dual hj t v) dual
        (label A C a dual x) (duration A C a dual x s t) (size A C a dual x) p hr δ

theorem sound [NeZero r] {hr : 2*r ≤ B} {hb : 2 ≤ B}
    {h : RowMove.Matrix.inside K r B (Tape.depth A a (k,l,L,d,j)) ≤
      RowMove.Matrix.extent K r B q (Tape.depth A a (k,l,L,d,j)) N}
    {F : Circuit (N+1)} (hw : good Z F p hr hb h δ) (hδ : 0 ≤ δ)
    (D u : ℕ) (hg : 1 ≤ g) {hL : 240 ≤ L} {hj : j ≤ d}
    {V : Circuit (Port.size A C a dual (k,l,L,d,j))}
    (hv : Port.Delivers A C a dual flip k l hL hj V) :
    Sound A C a dual flip k l hL hj g K D u r B q p N hr δ V
      (list Z A C a dual (k,l,L,d,j) g K D u r B q F hg V) := by
  obtain ⟨s,hs,hc,hd⟩ := Fan.extract hv
  refine ⟨s,hs,hc,hd,?_⟩
  intro t v
  refine propagate (U:=block Z A C a dual (k,l,L,d,j) g K D u r B q F hg V) hw hδ ?_ _
  intro i
  exact addressed Z K D u r B q hg hd hc hs t v (atTime A C a dual (k,l,L,d,j) i) F

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Focus Full
section

/-! A clean-output row of the full physical circuit is exactly one row of twice the generator on a selected word, and the identity otherwise. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Focus
variable (C : Focus n b p)

variable (R : C.loc.Bank)

theorem off (ha : ∀ u, C.active.test (read (R.bits u)) = false)
    (y : Bits (w b)) (ψ : Space n) :
    ⟪ReachPad C.pad (ket (R.bits y)),run C.circuit (ReachPad C.pad ψ)⟫_ℂ =
      ψ (R.bits y) := by
  have ht (u : Draws b p) : run C.turn (ReachPad C.cover (ket (join (R.bits y) (sampleSpace b p u)))) =
      ReachPad C.cover (ket (join (R.bits y) (sampleSpace b p u))) :=
    C.turn_run R y (digits _ u.1.val) (tail u.2.1 u.2.2) false ha
  rw [circuit,Draw.compression (sampleSpace b p) _ _ _ _ _ C.project _
    (fun _ => R.bits y) (sampleSpace b p) ht]
  have hc : Fintype.card (Draws b p) = 2^sample b p :=
    (Fintype.card_congr (sampleSpace b p)).trans (by simp [Bits])
  simp only [C.inactive R y _ (ha _),one_mul,Finset.sum_const,
    Finset.card_univ,hc,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [inv_mul_cancel_left₀ (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0))]

theorem on {H : Block b p} (hh : ∀ u, packed H (read (R.bits u)))
    (ha : ∀ u, C.active.test (read (R.bits u)) = true)
    (i : Fin (addresses b)) (ψ : Space n) :
    ⟪ReachPad C.pad (ket (C.base R i)),run C.circuit (ReachPad C.pad ψ)⟫_ℂ =
      ∑ j, mean H i j * ψ (C.base R j) := by
  let a := fun u : Draws b p => C.base R u.1
  let r := fun u : Draws b p => draw (b:=b) (p:=p) (i,u.2)
  have ht (u : Draws b p) :
      run C.turn (ReachPad C.cover (ket (join (C.base R i) (sampleSpace b p u)))) =
      ReachPad C.cover (ket (join (a u) (r u))) :=
    C.turn_run R (digits _ i.val) (digits _ u.1.val) (tail u.2.1 u.2.2) true ha
  rw [circuit,Draw.compression (sampleSpace b p) _ _ _ _ _ C.project _ a r ht,
    Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mean,mul_assoc,Finset.sum_mul,Fintype.sum_prod_type]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun z _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact congrArg (· * _) (C.spectrum_active R hh ha j i z u)

theorem valid {H : Block b p} (hh : ∀ u, packed H (read (R.bits u)))
    (ha : ∀ u, C.active.test (read (R.bits u)) = true)
    (i : Fin b) (ψ : Space n) :
    ⟪ReachPad C.pad (ket (C.base R (address i))),run C.circuit (ReachPad C.pad ψ)⟫_ℂ =
      ∑ j : Fin b, layer H i j * ψ (C.base R (address j)) := by
  rw [C.on R hh ha,sum_valid]
  rfl

end Focus

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Played
section

/-! The actual generated series at the dimensions and precision of the
retained query, with the per-call tensor certificate translated once. -/

set_option autoImplicit false
set_option maxHeartbeats 205000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

open Loss (wave observed update)
open Cell (Rows tailState)
open Tape (attach)
variable {s : Fin (Tape.index A C a dual x) → ℝ}

open DigitalPulse.Edge (violation frac)
open RowMove.Matrix (good)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped Classical _root_.Matrix
variable {δ : ℝ}

open DigitalPulse.Edge.Echo.Local (trigger)
open HaarFinalParam (power)

def Checked (A C a : ℝ) (dual flip : Bool) (x : Input) (hL : 240 ≤ x.2.2.1)
    (hj : x.2.2.2.2 ≤ x.2.2.2.1) (g K D u r B q p N : ℕ) (hr : 2*r ≤ B) (δ : ℝ)
    (V : Circuit (Port.size A C a dual x)) (U : Circuit (Active.width A C a dual x g K D u r B q N)) :=
  match x,hL,hj,V,U with
  | (k,l,_,_,_),hL,hj,V,U => Sound A C a dual flip k l hL hj g K D u r B q p N hr δ V U

theorem checked [NeZero r] {hr : 2*r ≤ B} {hb : 2 ≤ B}
    {h : RowMove.Matrix.inside K r B (Tape.depth A a x) ≤
      RowMove.Matrix.extent K r B q (Tape.depth A a x) N}
    {F : Circuit (N+1)} (hw : good Z F p hr hb h δ) (hδ : 0 ≤ δ)
    (D u : ℕ) (hg : 1 ≤ g) {hL : 240 ≤ x.2.2.1} {hj : x.2.2.2.2 ≤ x.2.2.2.1}
    {V : Circuit (Port.size A C a dual x)}
    (hv : Fan.Loaded A C a dual flip x hL hj V) :
    Checked A C a dual flip x hL hj g K D u r B q p N hr δ V
      (list Z A C a dual x g K D u r B q F hg V) := by
  rcases x with ⟨k,l,L,d,j⟩
  exact sound (k:=k) (l:=l) (hL:=hL) (hj:=hj) (V:=V) (flip:=flip) hw hδ D u hg hv

def played (Z : Request → ℤ) (A C a : ℝ) (dual flip side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) (T : Circuit N)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hL : 240 ≤ (Fan.Request.input z).2.2.1)
    (hj : (Fan.Request.input z).2.2.2.2 ≤ (Fan.Request.input z).2.2.2.1) :=
  Checked A C a dual flip (Fan.Request.input z) hL hj (slots z) (limit z) (labels side z)
    (alphabet z) (rank z) (capacity z) (Request.rounds z) (Request.groups z) (N+N)
    (Request.room z H.1) (Request.error A a z) (V (Fan.Request.input z))
    (circuitList Z A C a dual side V z (trigger T))

theorem play (side : Bool) (hZ : Request.valid Z) (ha : (power countPower:ℝ) ≤ a)
    (hA : 0 < A) (z : ℕ) (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (T : Circuit N) (hT : Request.accurate A a z H.1 T)
    {hL : 240 ≤ (Fan.Request.input z).2.2.1}
    {hj : (Fan.Request.input z).2.2.2.2 ≤ (Fan.Request.input z).2.2.2.1}
    (hv : Fan.Loaded A C a dual flip (Fan.Request.input z) hL hj (V (Fan.Request.input z))) :
    played Z A C a dual flip side V z T H hL hj := by
  obtain ⟨h,hw⟩ := Request.calibrate hZ ha hA z H hD T hT
  let _ : NeZero (rank z) := ⟨(Request.positive_rank z).ne'⟩
  exact checked (x:=Fan.Request.input z) (hL:=hL) (hj:=hj) (V:=V (Fan.Request.input z))
    (h:=h) hw (Real.exp_pos _).le (labels side z) (alphabet z) (slots_pos z) hv

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Focus TM
section

/-! Forward and inverse physical gate lists for the coherent selected matrix transition are uniform on one binary key. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Focus
variable (C : Focus n b p)

open OriginalAlphabet.Hot.Actual (fast_clog)
variable {L B P : ℕ → ℕ} {T : ∀ q, Focus (L q) (B q) (P q)}

structure Inputs (T : ∀ q, Focus (L q) (B q) (P q)) : Prop where
  length : Fast L
  dim : Fast B
  precision : Fast P
  offset : Fast (fun q => (T q).loc.a)
  test : Direct (fun q => (T q).active)

theorem Inputs.random (h : Inputs T) : Fast (fun q => sample (B q) (P q)) :=
  nplus (fast_clog.comp h.dim) (nplus (fast_const 1) h.precision)

theorem Inputs.addresses (h : Inputs T) : Port.Addresses (fun q => (T q).port) := by
  have hz := nplus h.length (fast_clog.comp h.dim)
  exact ⟨nplus h.length h.random,h.dim,h.precision,h.offset,h.length,hz,nplus hz (fast_const 1)⟩

theorem Inputs.flags (h : Inputs T) :
    Family (fun q => (T q).mode) ∧ Family (fun q => (T q).signed) ∧
    Family (fun q => (T q).reject) := by
  have ht := Direct.family (G:=fun q => (T q).active) h.test
  have ha := h.addresses
  exact ⟨⟨ht.direct.meet (print_bit ha.z),
    ht.paired.meet (print_bit (ha.z.comp TMPair.unpair.fst))⟩,
    ⟨ht.direct.meet ha.msb.direct,ht.paired.meet ha.msb.paired⟩,
    ⟨ht.direct.meet ha.test.direct,ht.paired.meet ha.test.paired⟩⟩

theorem Inputs.fast (h : Inputs T) : Fast (fun q => (T q).width) := by
  obtain ⟨hm,hs,hr⟩ := h.flags
  have h₁ := nplus (fast_const 3) (Direct.family (G:=fun q => (T q).active) h.test).direct.cost
  exact nplus h.addresses.length
    (nplus (nplus (nplus h₁ hm.direct.cost) hs.direct.cost) hr.direct.cost)

theorem uniform (h : Inputs T) :
    Uniform parameters (fun q => (T q).width) (fun q => (T q).circuit) := by
  obtain ⟨hm,hs,hr⟩ := h.flags
  have hw := uniform_waves h.addresses.length h.fast (Direct.family (G:=fun q => (T q).active) h.test) hm hs
    (fun q => (T q).ok) (fun q => (T q).mode_ok) (fun q => (T q).signed_ok)
    (fun q => (T q).first) (fun q => (T q).second) (fun q => (T q).third)
  have hg := (gate_uniform h.addresses.length hr.direct hr.paired
    (fun q => (T q).reject_ok)).2.1
  have ht := Window.Bank.uniform (U:=fun q => (T q).loc) h.length (fast_clog.comp h.dim)
    (nplus (fast_const 1) h.precision) h.offset h.test (fun q => (T q).ok)
  exact Draw.printer h.length h.random h.fast (fun q => (T q).cover)
    (TMAdjoint.uniform_append hw (widen_uniform hg h.fast (fun q => (T q).fourth)))
    (widen_uniform ht h.fast (fun q => (T q).first))

theorem inverse (h : Inputs T) :
    Uniform parameters (fun q => (T q).width) (fun q => dagger (T q).circuit) :=
  TMAdjoint.uniform_dagger (uniform h)

end Focus

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Tariff
section

/-! A fixed polynomial in the precision bounds the number of printed
visits. All allocated tensor invocations together are linear in K up to
another fixed polynomial, even when most of the slots are empty. -/

set_option autoImplicit false
set_option maxHeartbeats 205000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

open Polynomial (X)
open HaarFinalParam (power degree)
open DigitalPulse.Edge.Echo.Local (trigger selected)
open DigitalPulse.Edge.Scanned (substitute local_marks)

def exponent (A a : ℝ) :=
  countPower+4+PaddedPhysical.smallPower ((PulseAddress.accuracy (Tape.inner A) a+1)+1) (a+1)*4
def tariff (A C a : ℝ) (dual : Bool) : Polynomial ℕ :=
  Polynomial.C ((All.rate A C+3)*(PulseAddress.slope (Tape.inner A) a+2)) *
    X^(All.power (Tape.outer A a) a dual+2) * X^(exponent A a)
def packed (P : Polynomial ℕ) (u v : ℕ) := P*((2+X^u)*(2*X^v))
def totalPoly (A C a : ℝ) (dual : Bool) : Polynomial ℕ :=
  packed (tariff A C a dual) countPower (degree countPower)

theorem tariff_bound (A C a : ℝ) (dual : Bool) (z : ℕ)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z) :
    steps A C a dual z ≤ (tariff A C a dual).eval (Fan.Request.level z) := by
  have hD : 1 ≤ All.d (Tape.request (Fan.Request.input z)) :=
    by
      simp only [All.d,Tape.request,GridPrinter.Request.parse_key]
      exact hd
  have hx := All.width_bound A C (Tape.outer A a) (Tape.inner A) a dual hL hD
  have hs : Tape.index A C a dual (Fan.Request.input z) ≤
      All.price A C (Tape.outer A a) (Tape.inner A) a dual (Tape.request (Fan.Request.input z)) :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hx
  simp only [tariff,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
  exact Nat.mul_le_mul_right _ hs

theorem allocated (z : ℕ) (hL : 240 ≤ Fan.Request.level z) :
    slots z * (rank z)^2 ≤ (2+Fan.Request.level z^countPower)*limit z := by
  have h := PulseAddress.Bank.count_bound (x:=All.row (Tape.request (Fan.Request.input z)) 0)
  rw [All.row_level] at h
  rw [slot_eq]
  refine (allocation _ _ _).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left ?_ _))
  have hh := h hL
  rw [PulseAddress.Bank.count,All.row_level] at hh
  exact hh

theorem bill_calc {t s g r m K : ℕ} (ht : t ≤ s) (hg : g*r^2 ≤ m*K) (q : ℕ) :
    t*(g*q)*r^2 ≤ K*(s*(m*q)) := by
  rw [show t*(g*q)*r^2 = t*(g*r^2*q) by ring]
  refine (Nat.mul_le_mul ht (Nat.mul_le_mul_right q hg)).trans_eq ?_
  ring

theorem eval_poly (P : Polynomial ℕ) (u v L : ℕ) :
    (packed P u v).eval L = P.eval L*((2+L^u)*(2*L^v)) := by
  simp only [packed,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_ofNat]

theorem estimate (A C a : ℝ) (dual : Bool) (L : ℕ) :
    (totalPoly A C a dual).eval L =
      (tariff A C a dual).eval L * ((2+L^countPower)*(2*L^degree countPower)) := by
  exact eval_poly (tariff A C a dual) countPower (degree countPower) L

theorem bill (A C a : ℝ) (dual : Bool) (z : ℕ)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z) :
    uses A C a dual z * (rank z)^2 ≤ limit z*(totalPoly A C a dual).eval (Fan.Request.level z) := by
  have ht := tariff_bound A C a dual z hL hd
  have hg := allocated z hL
  rw [estimate]
  exact bill_calc ht hg (Request.rounds z)

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Focus Cost
section

/-! A dimension-only register allowance and gate bound hold uniformly over offsets, previous ancillas and controller values. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Focus
variable (C : Focus n b p)

def reserve (b p e : ℕ) :=
  sample b p + (3 + e + (e+(2+2)) +
    (e+((fetch b p (w b) 0 0 0 0).cost+2)) +
    (e+((check b p (w b) 0 0 0 0).cost+1+2)))

theorem reserve_eq : reserve b p C.active.cost = sample b p + C.space := by
  unfold reserve space mode signed reject
  simp only [Port.mode,Port.test,Port.msb,port,meet_cost,neg,bit,check,xor,same,either,meet,
    less,bus,fetch_cost,w]

theorem width_eq : C.width = n+reserve b p C.active.cost := by
  rw [C.reserve_eq,width,raw,Nat.add_assoc]

def charge (b p e : ℕ) :=
  2*(sample b p ^2+sample b p) + 48*reserve b p e + w b*(24*e+9)

theorem cost :
    1 ≤ C.circuit.length ∧ C.circuit.length ≤ charge b p C.active.cost := by
  have hp := gate_cost C.reject_ok
  constructor
  · rw [circuit,Draw.finish,List.length_append,List.length_append,List.length_append,prepare,
      List.length_append,widen_length]
    omega
  have hw := waves_cost C.ok C.mode_ok C.signed_ok C.first C.second C.third
  have ht := Window.Bank.cost C.loc C.ok
  refine (Draw.finish_cost C.cover C.prepare C.turn).trans ?_
  rw [charge,C.reserve_eq,prepare,List.length_append,widen_length,turn,widen_length]
  unfold space
  omega

theorem reserve_fast {L B P : ℕ → ℕ} (hb : Fast B) (hp : Fast P) (he : Fast L) :
    Fast (fun q => reserve (B q) (P q) (L q)) := by
  have hw := OriginalAlphabet.Hot.Actual.fast_clog.comp hb
  have hz := fast_const (α:=ℕ) 0
  have hc := (check_print hb hp hw hz hz hz hz).cost
  have hf := (read_matrix hb hp hw hz hz hz hz).cost
  have hu := nplus (nplus (fast_const 3) he) (nplus he (fast_const (2+2)))
  exact nplus (nplus hw (nplus (fast_const 1) hp))
    (nplus (nplus hu (nplus he (nplus hf (fast_const 2))))
      (nplus he (nplus (nplus hc (fast_const 1)) (fast_const 2))))

end Focus

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Common
section

/-! One command implementation and one coefficient machine work for
every parameter, tensor stream, choice of data lane and input state. -/

set_option autoImplicit false
set_option maxHeartbeats 205000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

open Polynomial (X)
open HaarFinalParam (power degree)
open DigitalPulse.Edge.Echo.Local (trigger selected)
open DigitalPulse.Edge.Scanned (substitute local_marks)

variable {T₀ : ∀ z, Circuit (M z)}

def records (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) (T : Circuit N) : Prop :=
  let F := trigger T
  let U := circuitList Z A C a dual side V z F
  let n := uses A C a dual z
  Trace F U n ∧ Trace (dagger F) (dagger U) n ∧ Trace (dagger T) U n ∧
  Trace T (dagger U) n ∧ Trace (selected T) U n ∧ F.length ≤ 30*T.length ∧
  U.length = steps A C a dual z * (Request.circuit Z A C a dual side V z F).length

theorem traced (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) (T : Circuit N) :
    records Z A C a dual side V z T := by
  have ht := visits Z A C a dual side V z (trigger T)
  have hx := substitute (local_marks T).1 ht
  have hy := substitute (local_marks T).2 ht
  rw [Nat.mul_one] at hx hy
  have hr := inverted hx
  rw [TMAdjoint.involutive] at hr
  exact ⟨ht,inverted ht,hx,hr,hy,(DigitalPulse.Edge.Echo.Local.trigger_bound T).2,
    price Z A C a dual side V z (trigger T)⟩

def ready (Z : Request → ℤ) (A C a : ℝ) (dual flip side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (P : Polynomial ℕ)
    (z : ℕ) (T : Circuit N) : Prop :=
  let x := Fan.Request.input z
  let L := Fan.Request.level z
  let W := drive A C a dual V z
  records Z A C a dual side V z T ∧
  (x.1 ≤ limit z → x.2.1 ≤ limit z → (power countPower:ℝ) ≤ a → 0 < A → 1 ≤ x.2.2.2.1 →
    (x.2.2.2.1:ℝ) ≤ Real.exp (a*x.2.2.1) → ∀ hL : 240 ≤ x.2.2.1,
    RationalPair.library.constant ≤ x.2.2.1 → 80*(a+1)+1 ≤ (x.2.2.1:ℝ) →
    ∀ hj : x.2.2.2.2 ≤ x.2.2.2.1,
    uses A C a dual z * (rank z)^2 ≤ limit z * (totalPoly A C a dual).eval L ∧
    steps A C a dual z * (W.length + (dagger W).length) ≤ limit z * P.eval L ∧
    ∀ H : PulseGrid.evolutionReady a (Request.target A a) L,
      Request.accurate A a z H.1 T → played Z A C a dual flip side V z T H hL hj)

theorem scaled {P Q : Polynomial ℕ} {k n m L : ℕ} (h : n ≤ P.eval L)
    (hw : m ≤ k*Q.eval L) : n*m ≤ k*(P*Q).eval L := by
  rw [Polynomial.eval_mul]
  exact (Nat.mul_le_mul h hw).trans_eq (by ring)

theorem setup (A C a : ℝ) (dual flip : Bool) :
    ∃ (Z : Request → ℤ) (P : Polynomial ℕ) (V : ∀ x, Circuit (Port.size A C a dual x)),
      Fast Z ∧ Request.valid Z ∧ Generation.Uniform GridPrinter.Request.parameters _ V ∧
      ∀ (side : Bool) (z N : ℕ) (T : Circuit N), ready Z A C a dual flip side V P z T := by
  obtain ⟨Z,hZ,hv⟩ := Request.coefficients
  obtain ⟨P,V,hV,_,_,hh⟩ := Request.generated A C a dual flip
  refine ⟨Z,tariff A C a dual*Request.polynomial A a P,V,hZ,hv,hV,?_⟩
  intro side z N T
  unfold ready
  dsimp only
  refine ⟨traced Z A C a dual side V z T,?_⟩
  intro hk hl ha hA hd hD hL hR he hj
  obtain ⟨hs,hp⟩ := hh (Fan.Request.input z) (limit z) hk hl (Nat.succ_pos _) ha hd hD hL hR he hj
  have hL' := level_eq z ((by decide : 1 ≤ 240).trans hL)
  have hc : 240 ≤ Fan.Request.level z := hL.trans hL'.ge
  have hc' : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z) := by rw [hL']; exact hD
  have h₀ := Request.budget V z hL hp
  rw [← hL'] at h₀
  exact ⟨bill A C a dual z hc hd,scaled (tariff_bound A C a dual z hc hd) h₀,
    fun H hT => play side hv ha hA z H hc' T hT hs⟩

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Coins
section

/-! A fixed bank of fair coins chooses the depth by its initial run of ones. All heads means rejection. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Coins
variable {d i κ : ℕ}

noncomputable def cut : {d : ℕ} → Bits d → ℕ
  | 0, _ => 0
  | d+1, u => if u 0 then cut (fun i : Fin d => u i.succ)+1 else 0

theorem cut_le (u : Bits d) : cut u ≤ d := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    rw [cut]
    split
    · exact Nat.succ_le_succ (ih _)
    exact Nat.zero_le _

theorem cut_cons (a : Bool) (u : Bits d) :
    cut (Fin.cons a u : Bits (d+1)) = if a then cut u+1 else 0 := by
  rw [cut]
  simp only [Fin.cons_zero,Fin.cons_succ]

theorem before (u : Bits d) (i : Fin d) (h : i.val < cut u) : u i = true := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    rw [cut] at h
    split at h
    · rename_i he
      cases i using Fin.cases with
      | zero => exact he
      | succ j => exact ih (fun k => u k.succ) j (Nat.lt_of_succ_lt_succ h)
    omega

theorem terminal (u : Bits d) (h : cut u < d) : u ⟨cut u,h⟩ = false := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases hu : u 0
    · have he : cut u = 0 := by rw [cut,hu]; rfl
      rw [show (⟨cut u,h⟩ : Fin (d+1)) = 0 from Fin.ext he]
      exact hu
    let v : Bits d := fun i => u i.succ
    have he : cut u = cut v+1 := by rw [cut,hu]; rfl
    have hv : cut v < d := by omega
    have hi : (⟨cut u,h⟩ : Fin (d+1)) = (⟨cut v,hv⟩ : Fin d).succ := Fin.ext he
    rw [hi]
    exact ih v hv

theorem cut_eq (u : Bits d) (i : Fin d) :
    cut u = i.val ↔ (∀ j : Fin d, j.val < i.val → u j = true) ∧ u i = false := by
  constructor
  · intro h
    refine ⟨fun j hj => before _ _ (hj.trans_eq h.symm),?_⟩
    have ht := terminal u (h.trans_lt i.isLt)
    rwa [show (⟨cut u,_⟩ : Fin d) = i from Fin.ext h] at ht
  rintro ⟨h₁,h₂⟩
  apply Nat.le_antisymm
  · by_contra! h
    exact Bool.false_ne_true (h₂.symm.trans (before _ _ h))
  by_contra! h
  have hx := h.trans i.isLt
  exact Bool.false_ne_true ((terminal u hx).symm.trans (h₁ ⟨_,hx⟩ h))

end Coins

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Machine
section

/-! Binary generation from the five fields of the original retained
query alone. The group budget is max(1,k+l), and no chronological index
is supplied by the caller. -/

set_option autoImplicit false
set_option maxHeartbeats 205000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

open Polynomial (X)
open HaarFinalParam (power degree)
open DigitalPulse.Edge.Echo.Local (trigger selected)
open DigitalPulse.Edge.Scanned (substitute local_marks)

variable {T₀ : ∀ z, Circuit (M z)}

open GridPrinter.Request (parse parse_fast parse_key)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Model.Generation (unsigned)

def issue (x : Input) := ask x (x.1+x.2.1-1) 0

theorem issued (x : Input) :
    Fan.Request.input (issue x) = x ∧ limit (issue x) = max 1 (x.1+x.2.1) ∧
    (issue x).unpair.2 = 0 := by
  obtain ⟨h,h',hi⟩ := asked x (x.1+x.2.1-1) 0
  exact ⟨h,h'.trans (by omega),hi⟩

theorem issue_fast : Fast issue := by
  have hx := fast_id (α:=Input)
  have hf := RawShuffle.difference (fadd hx.fst hx.snd.fst) (fast_const 1)
  have hn := pair_nat PulseAddress.Binary.key_fast hf
  have ht := pair_nat hn (fast_const 0)
  exact ht

theorem specialize {C : ∀ i, Circuit (M i)} (h : Generation.Uniform parameters M C) :
    Generation.Uniform GridPrinter.Request.parameters (fun x => M (issue x))
      (fun x => C (issue x)) := by
  let f := fun s => unsigned (issue (parse (TMParse.number s))) ++ TMParse.rest s
  have hf : Poly f := cat (fast_unsigned.comp (issue_fast.comp
    (parse_fast.comp TMParse.number_fast))) TMParse.rest_fast
  refine uniform_pullback h issue GridPrinter.Request.parameters f hf ?_
  intro x p
  unfold f GridPrinter.Request.parameters
  rw [Retained.Printer.request,TMParse.number_unsigned,TMParse.rest_unsigned,SmallEraseTM.query_eq]
  exact congrArg (fun w => unsigned (issue w) ++ unsigned p) (parse_key x)

def compiled (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (T : ∀ z, Circuit (M z)) (x : Input) :=
  circuitList Z A C a dual side V (issue x) (trigger (T (issue x)))

theorem machine (A C a : ℝ) (dual flip : Bool) :
    ∃ (Z : Request → ℤ) (P : Polynomial ℕ) (V : ∀ x, Circuit (Port.size A C a dual x)),
      Fast Z ∧ Request.valid Z ∧ Generation.Uniform GridPrinter.Request.parameters _ V ∧
      ∀ (side : Bool) (M : ℕ → ℕ) (T : ∀ z, Circuit (M z)),
        Fast M → Generation.Uniform parameters M T →
        let W := fun x => countWires A C a dual side (issue x) (M (issue x)+M (issue x))
        let U := compiled Z A C a dual side V T
        Fast W ∧ Generation.Uniform GridPrinter.Request.parameters W U ∧
        Generation.Uniform GridPrinter.Request.parameters W (fun x => dagger (U x)) ∧
        ∀ x : Input, ready Z A C a dual flip side V P (issue x) (T (issue x)) := by
  obtain ⟨Z,P,V,hZ,hv,hV,hr⟩ := setup A C a dual flip
  refine ⟨Z,P,V,hZ,hv,hV,?_⟩
  intro side M T hm hu
  have hf := DigitalPulse.Edge.Echo.Local.uniform_trigger hu
  have hs := uniform (F:=fun z => trigger (T z)) side hZ (fadd hm hm) hV hf
  have hw := hs.1.comp issue_fast
  have hg := specialize hs.2.1
  have hi := specialize hs.2.2
  exact ⟨hw,hg,hi,fun x => hr side (issue x) _ (T (issue x))⟩

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Coins Mean
section

/-! The stopping-time expectation evaluates the Horner recurrence exactly. A disabled word accepts just the zero-length term. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Coins
variable {d i κ : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def branch (κ : ℕ) (A : Matrix ι ι ℂ) (f : Bool) (d i k : ℕ) : Matrix ι ι ℂ :=
  if k < d ∧ (f = true ∨ k = 0) then halt κ (i+k) • A^k else 0

def avg (κ : ℕ) (A : Matrix ι ι ℂ) (f : Bool) (d i : ℕ) : Matrix ι ι ℂ :=
  ((2:ℂ)^d)⁻¹ • ∑ u : Bits d, branch κ A f d i (cut u)

theorem branch_succ (κ : ℕ) (A : Matrix ι ι ℂ) (f : Bool) (d i k : ℕ) :
    branch κ A f (d+1) i (k+1) =
      if f then A * branch κ A true d (i+1) k else 0 := by
  have he : i+(k+1) = i+1+k := by omega
  cases f <;> by_cases h : k < d <;> simp [branch,h,he,pow_succ']

theorem avg_succ (κ : ℕ) (A : Matrix ι ι ℂ) (f : Bool) (d i : ℕ) :
    avg κ A f (d+1) i = (2:ℂ)⁻¹ • (halt κ i • (1 : Matrix ι ι ℂ) +
      if f then A * avg κ A true d (i+1) else 0) := by
  unfold avg
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).sum_comp
    (fun u => branch κ A f (d+1) i (cut u)),Fintype.sum_prod_type,Fintype.sum_bool]
  have h₀ : branch κ A f (d+1) i 0 = halt κ i • (1 : Matrix ι ι ℂ) := by simp [branch]
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,cut_cons,if_true,Bool.false_eq_true,if_false,
    h₀,branch_succ,Finset.sum_const,Finset.card_univ]
  have hc : Fintype.card (Bits d) = 2^d := by simp [Bits]
  rw [hc,← Nat.cast_smul_eq_nsmul ℂ,Nat.cast_pow,Nat.cast_ofNat,
    pow_succ,mul_inv_rev,smul_add,smul_smul,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)),
    mul_one,add_comm]
  cases f <;> simp [smul_add,Finset.mul_sum,mul_smul]

theorem enabled (κ : ℕ) (H : Block b p) (d i : ℕ) :
    avg κ (layer H) true d i = kernel κ H d i := by
  induction d generalizing i with
  | zero => simp [avg,branch,kernel]
  | succ d ih => rw [avg_succ,if_pos rfl,ih,kernel]

theorem disabled (κ : ℕ) (A : Matrix ι ι ℂ) (d : ℕ) :
    avg κ A false (d+1) 0 = (2:ℂ)⁻¹ • (1 : Matrix ι ι ℂ) := by
  have hh : halt κ 0 = 1 := by
    rw [halt,stop_mean,factor,coeff]
    simp only [Nat.factorial_zero,Nat.cast_one,inv_one,one_mul]
    rw [← Nat.cast_ofNat (R:=ℝ) (n:=2),← Nat.cast_pow,round_natCast,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat]
    exact div_self (pow_ne_zero _ (by norm_num))
  rw [avg_succ,hh,one_smul,if_neg Bool.false_ne_true,add_zero]

end Coins

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Rows
section

/-! Physical data rows obtained by the generated sorter, including unused
requests and over-capacity groups. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupRows
open Model NandCompiler
open BitCircuit (code)
open DigitalPulse.Arithmetic (Input)
open RoutingRecord (Word)
open PulseRoute (Source bank widthN packed)
open PulseSlot (Row Slice mark cap_letters cap_count ofPacked)
open PulseSparse (Requests)
open RowMove.Hold (rest tail)
open RowMove.Field (order letters label)
open scoped Classical
variable {p k K w m d r b κ τ : ℕ}

def basis (b : ℕ) (v : Row K d (2^w) κ τ) : Slice K d (2^w) κ τ :=
  ⟨v.n,v.hn,v.hd,v.control,(fun i => if i = v.letters then 1 else 0),mark b v.letters⟩

def bits (a : Fin d × Tableaux.Word (b^2) (2^(w+1))) : Bits (tail d (2^(w+1)) b) :=
  join (code a.1) (code a.2 ∘ RowMove.Field.order (b^2) (2^(w+1)))

theorem basis_rest (b : ℕ) (v : Row K d (2^w) κ τ) :
    rest (basis b v) b (cap_letters w) (by positivity) =
      ket (bits (b:=b) (w:=w) (v.src b (cap_letters w) (by positivity)).2) := by
  simp only [rest,basis,PulseSlot.branch_mark]
  rw [Finset.sum_eq_single v.letters]
  · simp only [if_true,one_smul]
    rfl
  · intro i _ hi
    simp [hi]
  · exact fun h => (h (Finset.mem_univ _)).elim

def assigned (hk : k ≤ K) (R : Input (2^w) κ τ) (q : Requests p m)
    (x : Source p w k) (s : Fin m) : Row K (2^widthN (k+m)) (2^w) κ τ :=
  match q s with
  | none => ⟨0,Nat.zero_le _,(Nat.zero_le k).trans_lt (cap_count k m),Fin.elim0,R⟩
  | some a => ofPacked m hk a R (packed a x)

theorem assigned_src (b : ℕ) (hk : k ≤ K) (R : Input (2^w) κ τ) (q : Requests p m)
    (hq : PulseRoute.Unique q) (x : Source p w k) (s : Fin m) :
    (assigned hk R q x s).src b (cap_letters w) (by positivity) =
      (R,(bank (b^2) q x).2 s) := by
  cases h : q s with
  | some a =>
    rw [assigned,h]
    exact PulseSlot.bank_src b hk a R q hq s h x
  | none =>
    rw [assigned,h]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact (PulseRoute.length_zero q x s h).symm
    funext j
    rw [PulseRoute.bank_none q x s h j]
    apply Fin.ext
    exact (Row.digits_val _ _ _ _ j).trans (by simp)

end FourierSchur.OriginalAlphabet.GroupRows

end
end

-- Digital Pulse Edge TM Path Prefix
section

/-! The controller of stage i tests for at least i+1 leading ones. Cost is independent of the loop counter. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Coins
variable {d i κ : ℕ}

def leading (s d k : ℕ) :=
  every d fun j => either (const (decide (k ≤ j))) (bit (s+j))

theorem leading_good (hs : s+d ≤ n) (k : ℕ) : Good n (leading s d k) :=
  Good.every (fun _ hi => (constant _).either (atom (by omega))) (fun _ _ => rfl)

theorem leading_cost (s d k : ℕ) : (leading s d k).cost = 1 + (8+2)*d := rfl

def Located (x : ℕ → Bool) (s : ℕ) (u : Bits d) :=
  ∀ i : Fin d, x (s+i.val) = u i

theorem leading_ok {u : Bits d} (h : Located x s u) (hk : k ≤ d) :
    (leading s d k).test x = true ↔ k ≤ cut u := by
  rw [leading,all_test]
  constructor
  · intro he
    by_contra! hm
    have ht := he (cut u) (hm.trans_le hk)
    rw [either_eq] at ht
    have hz := (h ⟨cut u,hm.trans_le hk⟩).trans (terminal u _)
    simp [const,bit,hz,hm.not_ge] at ht
  intro he j hj
  rw [either_eq]
  by_cases hl : k ≤ j
  · simp [const,hl]
  have hh := (h ⟨j,hj⟩).trans (before u _ ((lt_of_not_ge hl).trans_le he))
  simp [bit,hh]

theorem active_eq {u : Bits d} (h : Located x s u) (hi : i < d) :
    (leading s d (i+1)).test x = decide (i < cut u) :=
  Bool.eq_iff_iff.mpr ((leading_ok h hi).trans decide_eq_true_iff.symm)

variable {S D K : ℕ → ℕ}

theorem leading_fast (hs : Fast S) (hd : Fast D) (hk : Fast K) :
    Direct (fun q => leading (S q) (D q) (K q)) := by
  intro q hq
  exact Printable.every (F:=fun z j => either (const (decide (K (q z) ≤ j)))
    (bit (S (q z)+j))) (hd.comp hq) (fun hj =>
      (print_const (EffectiveLibraryBinary.nat_le.comp ((hk.comp hq).pair hj))).either
        (print_bit (nplus (hs.comp hq) hj)))

theorem bounded (hd : Small D) (hk : Fast K) (he : ∀ q, K q ≤ D q) : Small K := by
  obtain ⟨P,hP⟩ := hd.bound
  exact EffectiveLibraryArithmetic.decode (EffectiveLibraryInteger.unsigned_iff.mpr hk)
    P (fun q => (he q).trans (hP q))

end Coins

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Stripe
section

/-! Wire identities at the boundary of the two compiled machines. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupRows
open Model NandCompiler
open BitCircuit (code)
open DigitalPulse.Arithmetic (Input)
open RoutingRecord (Word)
open PulseRoute (Source bank widthN packed)
open PulseSlot (Row Slice mark cap_letters cap_count ofPacked)
open PulseSparse (Requests)
open RowMove.Hold (rest tail)
open RowMove.Field (order letters label)
open scoped Classical
variable {p k K w m d r b κ τ : ℕ}

open Control
open Hot (rows)
open GridTensorCore (read read_at state)
open GroupFlat (slots glue lens words value)
open ClockLift (Stripe.split Stripe.merge)
open PulseRoutePlace (transport transport_apply transport_ket)
variable {N i t n a : ℕ}

abbrev count (k m : ℕ) := Nat.clog 2 (2^widthN (k+m))
abbrev digit (w : ℕ) := Nat.clog 2 (2^(w+1))
abbrev field (k m w b : ℕ) := count k m + b^2*digit w

theorem count_eq (k m : ℕ) : count k m = widthN (k+m) := Nat.clog_pow _ _ (by decide)
theorem digit_eq (w : ℕ) : digit w = w+1 := Nat.clog_pow _ _ (by decide)

theorem slot_capacity (k m w b : ℕ) :
    m*field k m w b = GroupFlat.packed k m w (b^2) := by
  rw [field,count_eq,digit_eq,Nat.mul_add,← Nat.mul_assoc]
  rfl

theorem len_at (B : ℕ) (q : Requests p m) (x : Source p w k) (j : Fin m)
    (u : Fin (count k m)) :
    slots B q x (rows m (count k m) ⟨j,u⟩).val =
      code ((bank B q x).2 j).1 u := by
  rw [← RowMove.Field.label_fin]
  have hu := u.isLt.trans_eq (count_eq k m)
  have hi : (rows m (count k m) ⟨j,u⟩).val = widthN (k+m)*j.val + u.val := by
    change u.val + count k m * j.val = _
    rw [← count_eq,add_comm]
  rw [slots,glue,hi,lens,if_pos (GroupFlat.offset j hu),value _ j hu]
  rfl

theorem data_at (B : ℕ) (q : Requests p m) (x : Source p w k) (j : Fin m)
    (u : Fin (B*digit w)) :
    slots B q x (m*count k m+(rows m (B*digit w) ⟨j,u⟩).val) =
      (code ((bank B q x).2 j).2 ∘ RowMove.Field.order B (2^(w+1))) u := by
  rw [RowMove.Field.ordered]
  obtain ⟨⟨l,z⟩,rfl⟩ := (rows B (digit w)).surjective u
  rw [RowMove.Field.letter_at]
  have hz := z.isLt.trans_eq (digit_eq w)
  have hi : (rows m (B*digit w) ⟨j,rows B (digit w) ⟨l,z⟩⟩).val =
      (w+1)*(finProdFinEquiv (j,l)).val + z.val := by
    change z.val+digit w*l.val+B*digit w*j.val = (w+1)*(l.val+B*j.val)+z.val
    rw [← digit_eq]
    ring
  have he : m*count k m = lens k m := congrArg (m*·) (count_eq k m)
  rw [slots,glue,hi,he,if_neg (by omega),Nat.add_sub_cancel_left,
    value _ (finProdFinEquiv (j,l)) hz]
  rfl

end FourierSchur.OriginalAlphabet.GroupRows

end
end
