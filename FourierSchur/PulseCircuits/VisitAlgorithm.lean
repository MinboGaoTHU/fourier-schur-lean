import FourierSchur.PulseCircuits.VisitPayment
import FourierSchur.PulseCircuits.VariableScan
import FourierSchur.PulseCircuits.UseDigits
import FourierSchur.AlphabetCircuits.GridSurround
import FourierSchur.Interactions.ShareNarrow
import FourierSchur.SparsePulses.SampleEmpty
import FourierSchur.PulseCircuits.VariableVacuum
import FourierSchur.PulseCircuits.Run
import FourierSchur.PulseCircuits.RestrictFlip
import FourierSchur.CircuitPrimitives.SmallUniformPathUpdate

-- Pulse Slot Visit Algorithm
section

/-! The very same row program occurs q times at each physical group. The reverse pass traces the dagger sublists in reverse order. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.WithControl
open Guard (Trace Certified both_sides)
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact PulseGrid PulseSlot HaarDynamics HaarPulse PulseCoordinate HaarTail HaarPulse.Pulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r p w b q N κ τ M : ℕ} {t δ : ℝ}

variable {j₀ : ℕ} {R₀ : Circuit j₀}
open Arithmetic (work digits stageLoad)
open Guard (device device_cost device_length)
variable {H d : ℕ}
universe u
theorem algorithm_7_2 {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K k l g r p w b q : ℕ) (L : ℝ) (hg : g = 2^p) (hrb : 2*r ≤ b), r = 2^w →
      0 < K → k ≤ K → l ≤ K → ∀ hb : 2 ≤ b, 0 < q → 1 ≤ L →
      7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      ∀ (dual : Bool) (y : PulseChoice) (t : ℝ), |t| ≤ 1 →
      let op := chosen (g:=g) r ⟨p,hg⟩ dual y
      let d := digits A c L
      let j := work d + ticks d
      let f := initialGrid (2*d) k l g r y.2.2.1
      let P := directCharge F B s E b σ A c L
      ∃ N, ∃ hw : Guard.widthAt b j ≤ N, ∃ T : Circuit N, ∃ R : Circuit (N+1),
        (T.length:ℝ) ≤ P ∧ Guard.Solves hb hw T (Real.exp (-(A+c+2)*L)) ∧
        PulseSparsePlace.Controls T R ∧ R.length ≤ 22*T.length ∧
      ∃ M, ∃ e : basisWidth (2*d) k l g r ≤ M, ∃ C : Circuit M,
        Visit.Paid T C (g*q) (Edge.overhead K k l p w b q d y) ∧
        Trace R C (g*q) ∧ Trace (dagger R) (dagger C) (g*q) ∧
        (∃ m ≤ Edge.overhead K k l p w b q d y, C.length = m + (g*q)*R.length) ∧
        C.length ≤ Edge.overhead K k l p w b q d y + (22*g*q)*⌈P⌉₊ ∧
        (dagger C).length = C.length ∧
        ∀ (I : Type u) (v : I → W k l g r), Summable (fun i => ‖v i‖^2) →
          (∀ i, Promise k l hrb op q j t (v i)) →
          let x := fun i => f (v i)
          let z := fun i => f ((op.groupH k l).U t (v i))
          let η := √(∑' i, ‖v i‖^2) * (g*Real.exp (-A*L))
          let ef := fun i => ‖defect C e (x i) (z i)‖^2
          let er := fun i => ‖defect (dagger C) e (z i) (x i)‖^2
          (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by
  obtain ⟨F,B,s,E,hF,hB,H⟩ := Scanned.algorithm_7_2.{u} hσ hA hc
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro K k l g r p w b q L hg hrb hr hK hk hl hb hq hL hL' he hq' dual y t ht op d j f P
  obtain ⟨N,hw,T,R,hT,hsol,hrc,hR,M,e,C,ht,hrev,hp,hrest⟩ :=
    H K k l g r p w b q L hg hrb hr hK hk hl hb hq hL hL' he hq' dual y t ht
  exact ⟨N,hw,T,R,hT,hsol,hrc,hR,M,e,C,Visit.paid hrc hR ht hp,ht,hrev,hp,hrest⟩

end FourierSchur.DigitalPulse.Edge.WithControl

end
end

-- Pulse Slot Visit Dense
section

/-! Require only those padded calls that occur in the printed outer product. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open OriginalAlphabet OriginalAlphabet.VacuumGrid
variable {s a₀ q : ℕ} {Z : Model.Circuit s}
open OriginalAlphabet.PulseAddress (Used direct of_member)
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open HaarFinalParam
open PaddedPhysical (countPower SetZero)
variable {j K L d price : ℕ} {A a y : ℝ}

theorem finite_restricted
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (hd : 1 ≤ d) (hD : (d:ℝ) ≤ Real.exp (a*L)) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (he : (2*bill A a)^2 ≤ L) (hj : 1 ≤ j) (h : j ≤ g*r) (dual : Bool)
    (hy : |y| ≤ ((g*r:ℕ):ℝ)/d)
    (hf : ∀ t : ℝ, Used L A a dual y t →
      Visit.path.{0} Z a₀ q hg hr k l a (A+1+1+1) (designCoefficient a) price dual false t) :
    let e := size_eq hg hr
    ∃ M, ∃ hw : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      budget Z a₀ V (earlier L A a dual*q) (restrictedPrice k l g r L d price a A) ∧
      ∀ x : States k l g r, SetZero x → ‖x‖ = 1 →
        ‖defect V hw (data k l e x)
          (data k l e (QueryPrecision.evolution (restricted k l h dual) (g*r:ℕ) y x))‖ ≤
          Real.exp (-A*L) := by
  intro e
  have hb (t : ℝ) (ht : Used L A a dual y t) :=
    Visit.finite_block (k:=k) (l:=l) (A:=A+1+1) hg hr hL ha (by linarith) hD hk hk' dual t (hf t ht)
  cases dual
  · obtain ⟨M,hw,V,hV,hv⟩ := hb y (direct _ _ _ _)
    refine ⟨M,hw,V,?_,?_⟩
    · rw [earlier, if_neg (by decide), one_mul]
      exact hV.mono (block_le_price hL)
    intro x hx hn
    exact (hv x hx hn).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
  · let p := sequence L (A+1) (a+1) y
    have hs' := (chosen_regime hL ha hD hg hr).2.1
    obtain ⟨hp,_⟩ := sequence_cost hL hd e hy (A+1) (a+1)
    obtain ⟨M,hw,V,hV,hv⟩ := Visit.sequence_circuit (k:=k) (l:=l) e hj h p
      (fun z hz => hb z.2 (of_member hz))
    refine ⟨M,hw,V,?_,?_⟩
    · have heq : p.length = earlier L A a true := PulseAddress.Outer.length_eq L (A+1) (a+1) y
      rw [← heq]
      exact hV.mono (Nat.mul_le_mul_right _ hp)
    intro x hx hn
    have hprog := (contraction_program h hL hd e hs' hy (bill_exponent he) x hn).2.2
    exact (adjust e hw V x (Duhamel.evolve (pulseFlow k l h) p 1 x) _).trans
      ((add_le_add (hv x ⟨hx,hn⟩) hprog).trans (error_sum hL he hp))

theorem finite_original
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (hd : 1 ≤ d) (hD : (d:ℝ) ≤ Real.exp (a*L)) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (he : (2*bill A a)^2 ≤ L) (hj : 1 ≤ j) (h : j ≤ d) (dual : Bool)
    {x : ℝ} (hx : |x| ≤ 1)
    (hf : ∀ t : ℝ, Used L A a dual (x*(g*r:ℕ)/d) t →
      Visit.path.{0} Z a₀ q hg hr k l a (A+1+1+1) (designCoefficient a) price dual false t) :
    let e := size_eq hg hr
    let hw := width_le hg hr
    let f := fun v => data k l e (pad k l (inside (h.trans hw)) hw v)
    ∃ M, ∃ hp : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      budget Z a₀ V (earlier L A a dual*q) (restrictedPrice k l g r L d price a A) ∧
      ∀ v : HaarPair.Space k l j d, ‖v‖ = 1 →
        ‖defect V hp (f v) (f (QueryPrecision.evolution (interaction k l j d dual) d x v))‖ ≤
          Real.exp (-A*L) := by
  intro e hw f
  have hs : 0 < g*r := hd.trans hw
  obtain ⟨M,hp,V,hV,hv⟩ := Visit.finite_restricted (k:=k) (l:=l)
    hg hr hL ha hA hd hD hk hk' he hj (h.trans hw) dual (PaddedTime.rescale hx (g*r) d) hf
  refine ⟨M,hp,V,hV,?_⟩
  intro v hn
  have hu := hv (pad k l (inside (h.trans hw)) hw v) (pad_setZero _ hw v) ((pad_norm _ hw v).trans hn)
  rw [exact_evolution _ hw hs] at hu
  exact hu

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Unpad
section

/-! Remove the padding without changing the call tree. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open OriginalAlphabet OriginalAlphabet.VacuumGrid
variable {s a₀ q : ℕ} {Z : Model.Circuit s}
open OriginalAlphabet.PulseAddress (Used direct of_member)
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open HaarFinalParam
open PaddedPhysical (countPower SetZero)
variable {j K L d price : ℕ} {A a y : ℝ}

theorem dense_marked
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (hd : 1 ≤ d) (hD : (d:ℝ) ≤ Real.exp (a*L)) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (he : (2*bill A a)^2 ≤ L) (hj : 1 ≤ j) (h : j ≤ d) (dual : Bool)
    {x : ℝ} (hx : |x| ≤ 1)
    (hf : ∀ t : ℝ, Used L A a dual (x*(g*r:ℕ)/d) t →
      Visit.path.{0} Z a₀ q hg hr k l a (A+1+1+1) (designCoefficient a) price dual false t) :
    marked Z a₀ (earlier L A a dual*q) k l j d dual x
      (restrictedPrice k l g r L d price a A) (Real.exp (-A*L)) := by
  let e := size_eq hg hr
  let hi := h.trans (width_le hg hr)
  obtain ⟨M,hw,V,hV,hv⟩ := Visit.finite_original (k:=k) (l:=l)
    hg hr hL ha hA hd hD hk hk' he hj h dual hx hf
  refine ⟨M,original_room e hi hw,unpadCircuit e hi hw V,Visit.unpad e hi hw hV,?_⟩
  intro v hn
  rw [unpad_norm]
  exact hv v hn

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Receipt
section

/-! The compiled interaction with its actual Section 6 transcript
and relative norm error, also for the exact reversed gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Printer
open Model OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Bank
open PulseGrid PulseCompact
open WithBank (aim aim_le)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
variable {A B C σ : ℝ} {dual : Bool} {x : ℕ}

theorem audited_interaction (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) (dual : Bool) :
    let a := growth C
    let B := Tape.inner (A+1)
    let T := aim A a
    A ≤ T ∧
    ∃ Q : All.clocks B a, Outputs T C dual Q ∧
    ∃ F G : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < G ∧
      ∀ x, let L := All.L x
           let D := All.d x
           let K := upper x
           let b := interactionBlock K L D
           let z := directFourier b L a (innerGoal T) F s
           let V := print T C dual Q x
           allSizes T C ≤ L → ∀ hx : 0 < K, 1 ≤ D →
             (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
             ∃ o, ∃ U : Circuit o, (U.length:ℝ) ≤ fourierPrice b L G σ z E ∧
               solved U (interactionGroup K L D) L a (T+1+1+1+1+1) ∧
             ∃ t : TapeValues T C dual x,
               All.Copies T C (T+1+1) dual Q x t ∧ PerVisit T C dual Q x hx t ∧
               Supplies L D T C a dual (All.readTape t) ∧
               V.length + (dagger V).length ≤ K*(clockBudget T C B).eval L ∧
               Ledger K L D T C dual ∧
               ∀ k l j : ℕ, k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
               installed.{0} U K k l j L D T C dual ∧ auditable U K k l j L D T C dual := by
  obtain ⟨ht,Q,hq,F,G,s,E,hF,hG,H⟩ := counted_interaction.{0} hσ hA C dual
  refine ⟨ht,Q,hq,F,G,s,E,hF,hG,?_⟩
  intro x L D K b z V hl hx hd hD hK
  obtain ⟨o,U,hU,hu,t,hc,hv,hs,hp,hr,hw⟩ := H x hl hx hd hD hK
  refine ⟨o,U,hU,hu,t,hc,hv,hs,hp,hr,?_⟩
  intro k l j hk hl' hj hj'
  have hi := hw k l j hk hl' hj hj'
  exact ⟨hi,audit (interaction_ready hl).1 hi⟩

end FourierSchur.PulseSlot.Visit.Printer

end
end

-- Pulse Slot Visit Sign TM
section

/-! Clamp the second sign visit to the address of the first sign visit.
All six counters are computed from the input, including branch choices. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Printer.SignedRows
open OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Bank
open Model EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters)
open SmallUniform (indexed uniform_reindex)
open GridPrinter.Request (change_width)
open Hot.Actual (pair_nat)
variable {A C B a : ℝ} {dual : Bool} {x : ℕ} {W : ℕ → ℕ}

open GridPrinter (fadd fmul)
theorem prefix_fast (A C : ℝ) :
    Fast (fun x => timePrecision (All.L x) A C + 1) :=
  fadd (fmul (fast_const (2*⌈A+1+(4*C+2)⌉₊)) All.L_fast) (fast_const 1)

def clipped (A C : ℝ) (dual : Bool) (z : ℕ) : Address :=
  let v := expand A C dual z
  (min v.1 (timePrecision (All.L z.unpair.1) A C+1), v.2)

theorem clipped_fast (A C : ℝ) (dual : Bool) : Fast (clipped A C dual) := by
  have he := expand_fast A C dual
  have hp := (prefix_fast A C).comp TMPair.unpair.fst
  exact (SmallUniform.min_fast.comp (he.fst.pair hp)).pair he.snd

def addr (A C : ℝ) (dual : Bool) (z : ℕ) :=
  cell (parities A C dual z.unpair.1) (pulses z.unpair.1) (clipped A C dual z)

theorem addr_fast (A C : ℝ) (dual : Bool) : Fast (addr A C dual) := by
  have ho := (parities_fast A C dual).comp TMPair.unpair.fst
  have ht := pulses_fast.comp TMPair.unpair.fst
  have h := clipped_fast A C dual
  exact fadd (fmul h.fst (fmul ho ht)) (fadd (fmul h.snd.fst ht) h.snd.snd.snd.fst)

theorem index_val (p : ℕ) (i : Fin (p+1+2)) :
    (Visit.index p i).val = min i.val (p+1) := by
  cases i using Fin.addCases (m:=p+1) (n:=2) with
  | left j =>
    rw [Visit.index,Fin.append_left,Fin.val_castAdd,Fin.val_castAdd,min_eq_left j.isLt.le]
  | right j =>
    rw [Visit.index,Fin.append_right,Fin.val_last,Fin.val_natAdd]
    omega

def count (A C : ℝ) (dual : Bool) (x : ℕ) :=
  (places A C x+1) * (parities A C dual x * (rounds A C x * (pulses x * (slots x * powers x))))

theorem count_fast (A C : ℝ) (dual : Bool) : Fast (count A C dual) :=
  fmul (fadd (places_fast A C) (fast_const 1)) (fmul (parities_fast A C dual)
    (fmul (rounds_fast A C) (fmul pulses_fast (fmul slots_fast powers_fast))))

def arrange (A C : ℝ) (dual : Bool) (D : ∀ x, ℕ → Circuit (W x)) :=
  fun x i => D x (addr A C dual (Nat.pair x i))

theorem uniform_arrange {D : ∀ x, ℕ → Circuit (W x)}
    (h : Generation.Uniform parameters (fun z => W z.unpair.1) (indexed D))
    (A C : ℝ) (dual : Bool) :
    Generation.Uniform parameters (fun z => W z.unpair.1) (indexed (arrange A C dual D)) := by
  let f := fun z : ℕ => Nat.pair z.unpair.1 (addr A C dual z)
  have hf : Fast f := pair_nat TMPair.unpair.fst (addr_fast A C dual)
  refine change_width (uniform_reindex h hf) ?_ ?_
  · intro i
    simp only [f,Nat.unpair_pair]
  intro i
  have hd {u v : ℕ × ℕ} (he : u = v) : HEq (D u.1 u.2) (D v.1 v.2) := by
    subst v
    rfl
  simp only [indexed,arrange,Nat.pair_unpair]
  exact hd (u:=(f i).unpair) (v:=(i.unpair.1,addr A C dual i)) (Nat.unpair_pair _ _)

abbrev SignedItems (A C : ℝ) (dual : Bool) (x : ℕ) :=
  SignedTrace (upper x) (All.L x) (All.d x) A C dual

def program (A C : ℝ) (dual : Bool) (x : ℕ) : List (SignedItems A C dual x) :=
  signedCalls (upper x) (All.L x) (All.d x) A C dual

theorem program_length (A C : ℝ) (dual : Bool) (x : ℕ) :
    (program A C dual x).length = count A C dual x := by
  rw [program,signedCalls,size]
  rfl

def row (z : SignedItems A C dual x) :=
  location (show Items A C dual x from unsign (K:=upper x) (L:=All.L x) (D:=All.d x)
    (A:=A) (C:=C) (dual:=dual) z)

theorem lookup_at (z : SignedItems A C dual x) :
    addr A C dual (Nat.pair x (position z)) = (row z).1.val := by
  have he : expand A C dual (Nat.pair x (position z)) = fields z := by
    simp only [expand,Nat.unpair_pair]
    exact decode_position z
  rw [addr,clipped,he,Nat.unpair_pair]
  have hw : (min (fields z).1 (timePrecision (All.L x) A C + 1), (fields z).2) =
      fields (unsign (K:=upper x) (L:=All.L x) (D:=All.d x) (A:=A) (C:=C) (dual:=dual) z) := by
    simp only [fields,unsign,index_val]
  rw [hw]
  exact cell_exact (show Items A C dual x from unsign (K:=upper x) (L:=All.L x)
    (D:=All.d x) (A:=A) (C:=C) (dual:=dual) z)

theorem exact_row (D : ∀ x, ℕ → Circuit (W x)) (z : SignedItems A C dual x) :
    arrange A C dual D x (position z) = D x (row z).1.val := by
  rw [arrange,lookup_at z]

theorem at_ordinal (D : ∀ x, ℕ → Circuit (W x)) {i : ℕ}
    (hi : i < (program A C dual x).length) :
    arrange A C dual D x i = D x (row ((program A C dual x)[i])).1.val := by
  have he := get_position _ (List.getElem?_eq_getElem hi)
  exact (congrArg (arrange A C dual D x) he).trans (exact_row D _)

end FourierSchur.PulseSlot.Visit.Printer.SignedRows

end
end

-- Pulse Slot Visit Sign Print
section

/-! A uniform printer and inverse for all clocks in chronological order.
Both sign occurrences are included. The convention for the unused zero-size request is a single row.
At every valid size the array has precisely one row per visit. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Printer.SignedRows
open OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Bank
open Model EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters)
open SmallUniform (indexed)
open EffectiveLibraryBinary (nat_le)
open GridPrinter (fadd)
open GridPrinter.Request (parse key parse_key)
variable {A B C a : ℝ} {dual : Bool} {x : ℕ}

def extent (A C : ℝ) (dual : Bool) (x : ℕ) := max 1 (count A C dual x)

theorem extent_fast (A C : ℝ) (dual : Bool) : Fast (extent A C dual) := by
  have hc := count_fast A C dual
  unfold extent
  simp only [max_def]
  exact A2TM.choose (nat_le.comp ((fast_const 1).pair hc)) hc (fast_const 1)

theorem extent_eq (A C : ℝ) (dual : Bool) (hx : 0 < upper x) :
    extent A C dual x = (program A C dual x).length := by
  rw [extent,program_length]
  have hl : 0 < All.L x := Nat.succ_pos _
  have hp : 0 < pulses x := Bank.total_pos hl
  have ho : 0 < parities A C dual x := by
    cases dual
    · exact Nat.zero_lt_one
    have h := Bank.Contraction.outer_pos (A+1+1) (growth C) (All.row x 0)
    rw [Bank.Contraction.outerCount,All.row_level] at h
    exact h
  have hn : 0 < rounds A C x := pow_pos hl _
  have hg : 0 < slots x := by
    unfold slots width
    split
    · unfold Moments.groupCount
      positivity
    exact Nat.mul_pos hp hx
  have hq : 0 < powers x := by
    rw [powers,PulseGrid.exact_repeats]
    exact Nat.mul_pos (by decide) (pow_pos hl _)
  exact max_eq_right (Nat.mul_pos (Nat.succ_pos _)
    (Nat.mul_pos ho (Nat.mul_pos hn (Nat.mul_pos hp (Nat.mul_pos hg hq)))))

def space (A C B a : ℝ) (dual : Bool) (x : ℕ) := extent A C dual x * (All.ticks B a x+2)

def print (A C : ℝ) (dual : Bool) (D : All.clocks B a) :
    ∀ x, Circuit (space A C B a dual x) :=
  Bank.circuit (W:=fun x => All.ticks B a x+2) (extent A C dual) (arrange A C dual D)

theorem uniform_print {D : All.clocks B a}
    (hu : Generation.Uniform parameters (fun z => All.ticks B a z.unpair.1+2) (indexed D))
    (hl : ∀ x i, 1 ≤ (D x i).length) (A C : ℝ) (dual : Bool) :
    Generation.Uniform parameters _ (print A C dual D) ∧
    Generation.Uniform parameters _ (fun x => dagger (print A C dual D x)) := by
  have ht : Fast (All.ticks B a) := GridPrinter.fmul (fast_const _) All.L_fast
  have hh := Bank.uniform (D:=arrange A C dual D)
    (fun x => show 0 < extent A C dual x from Nat.zero_lt_one.trans_le (le_max_left 1 (count A C dual x)))
    (extent_fast A C dual) (fadd ht (fast_const 2)) (uniform_arrange (D:=D) (W:=fun x => All.ticks B a x+2) hu A C dual)
    (fun x i => hl x (addr A C dual (Nat.pair x i.val)))
  exact ⟨hh,TMAdjoint.uniform_dagger hh⟩

end FourierSchur.PulseSlot.Visit.Printer.SignedRows

end
end

-- Pulse Slot Visit Sign Emit
section

/-! Actual ket equalities for the chronological array. Each visit uses
the sample from the corresponding cell of the unexpanded tape. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Printer.SignedRows
open Model OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Bank
open GridTensorCore (state)
open Hot (rows)
open PulseCompact (clockWord)
open SmallEraseTM (parameters)
open SmallUniform (indexed)
variable {A B C : ℝ} {dual : Bool} {x : ℕ} {m n : ℕ}

theorem prepared_rows (Q : Fin n → Circuit (m+2)) (s : Fin n → ℝ)
    (he : ∀ i, Q i = Clock.circuit (BitCircuit.code (clockWord m (s i)))) :
    (bank Q).length + (dagger (bank Q)).length ≤ 4*(n*(m+2)) ∧
      run (bank Q) (Bank.blank n m) = loaded n m s ∧
      run (dagger (bank Q)) (loaded n m s) = Bank.blank n m := by
  have hh : (bank Q).length ≤ n * (2*(m+2)) :=
    (length_bank Q (l:=m+2) (fun i => by rw [he]; exact Clock.length _)).2
  have hw : run (bank Q) (Bank.blank n m) = loaded n m s := by
    rw [Bank.blank,run_bank,loaded]
    apply congrArg (state (rows n (m+2)))
    funext i
    rw [he]
    exact (Clock.prepare _).1
  refine ⟨?_,hw,by rw [run_dagger,← hw,LinearIsometryEquiv.symm_apply_apply]⟩
  rw [dagger_cost]
  rw [Nat.mul_left_comm] at hh
  omega

def expandTape (hx : 0 < upper x) (s : TapeValues A C dual x)
    (i : Fin (extent A C dual x)) : ℝ :=
  s (row ((program A C dual x)[i.val]'(by rw [← extent_eq A C dual hx]; exact i.isLt))).1

def PerVisit (A C : ℝ) (dual : Bool) (D : All.clocks B (growth C)) (x : ℕ)
    (hx : 0 < upper x) (s : TapeValues A C dual x) : Prop :=
  let m := All.ticks B (growth C) x
  let n := extent A C dual x
  let U := print A C dual D x
  let v := expandTape hx s
  (∀ i : Fin n, arrange A C dual D x i.val =
    Clock.circuit (BitCircuit.code (clockWord m (v i)))) ∧
  U.length + (dagger U).length ≤ 4*(n*(m+2)) ∧
  run U (Bank.blank n m) = loaded n m v ∧ run (dagger U) (loaded n m v) = Bank.blank n m

theorem per_visit {D : All.clocks B (growth C)} {s : TapeValues A C dual x}
    (hx : 0 < upper x) (hs : All.Copies A C (A+1+1) dual D x s) :
    PerVisit A C dual D x hx s := by
  let m := All.ticks B (growth C) x
  let n := extent A C dual x
  let E : Fin n → Circuit (m+2) := fun i => arrange A C dual D x i.val
  have he (i : Fin n) : E i =
      Clock.circuit (BitCircuit.code (clockWord m (expandTape hx s i))) := by
    have hi : i.val < (program A C dual x).length := by
      rw [← extent_eq A C dual hx]
      exact i.isLt
    unfold E
    rw [at_ordinal (W:=fun x => All.ticks B (growth C) x+2) D hi]
    exact (hs.1 _).2.2.2
  exact ⟨he,prepared_rows E (expandTape hx s) he⟩

end FourierSchur.PulseSlot.Visit.Printer.SignedRows

end
end

-- Pulse Slot Visit Sign Uniform
section

/-! The shared and signed clock programs (shared tape and expanded tape) use
the same dyadic sample on every chronological occurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Printer.SignedRows
open Model OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Bank
open EffectiveLibraryBits
open SmallEraseTM (parameters)
open SmallUniform (indexed)
open GridPrinter (fadd)
open WithBank (aim sync_depth)
variable {A B C : ℝ} {dual : Bool} {x : ℕ}

def Outputs (A C : ℝ) (dual : Bool) (D : All.clocks B (growth C)) : Prop :=
  All.Machines A C (A+1+1) dual D ∧
  Generation.Uniform parameters _ (print A C dual D) ∧
  Generation.Uniform parameters _ (fun x => dagger (print A C dual D x))

theorem generated (A C : ℝ) (dual : Bool) :
    let a := growth C
    let B := Tape.inner (A+1)
    let U := aim A a
    ∃ D : All.clocks B a, Outputs U C dual D ∧
      ∀ x, 240 ≤ All.L x → 1 ≤ All.d x → ∀ hx : 0 < upper x,
        ∃ s : TapeValues U C dual x,
          All.Copies U C (U+1+1) dual D x s ∧ PerVisit U C dual D x hx s ∧
          Supplies (All.L x) (All.d x) U C a dual (All.readTape s) := by
  intro a B U
  obtain ⟨D,hu,hv,hl,h⟩ := All.literal U C (U+1+1) B a dual
  have hr := uniform_print (D:=D) hu hl U C dual
  have ht : Fast (All.ticks B a) := GridPrinter.fmul (fast_const _) All.L_fast
  have hw := Bank.uniform (D:=D) (All.cells_pos U C (U+1+1) a dual)
    (All.cells_fast U C (U+1+1) a dual) (fadd ht (fast_const 2)) hu (fun x i => hl x i.val)
  refine ⟨D,⟨⟨hu,hv,hw,TMAdjoint.uniform_dagger hw⟩,hr⟩,?_⟩
  intro x hL hd hx
  choose s hs using fun i : Fin (All.cells U C (U+1+1) a dual x) => h x hL hd i.val
  have hc := All.copies hL hd hs
  exact ⟨s,hc,per_visit hx hc,All.supplies (sync_depth A a) hL hd hc.2.1⟩

end FourierSchur.PulseSlot.Visit.Printer.SignedRows

end
end

-- Pulse Slot Visit Sign Cost
section

/-! Non-oracle gates for the ordered clock tape and its inverse, priced
against exactly the weighted sum used in the interaction proof. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Printer.SignedRows
open Model OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Bank
open Polynomial (X)
open PaddedPhysical (countPower)
variable {A B C : ℝ} {dual : Bool} {x K L D b m n : ℕ}

theorem extent_le (hL : 240 ≤ All.L x) (hx : 0 < upper x) (A C : ℝ) (dual : Bool) :
    extent A C dual x ≤ 2*allowance (upper x) (All.L x) (All.d x) A C := by
  rw [extent_eq A C dual hx]
  exact (sign_length _ _ _ _ _ _).trans (Nat.mul_le_mul_left _ (length_le hL _ _ _ _ _))

theorem cost {P : Polynomial ℕ} {Q : All.clocks B (growth C)} {s : TapeValues A C dual x}
    (hL : 240 ≤ All.L x) (hx : 0 < upper x)
    (hs : PerVisit A C dual Q x hx s)
    (hw : (∑ _ : Fin (allowance (upper x) (All.L x) (All.d x) A C),
      interactionBlock (upper x) (All.L x) (All.d x)^2) ≤
        upper x * P.eval (All.L x)) :
    let V := print A C dual Q x
    V.length + (dagger V).length ≤ 2*(upper x * (extra P (slope B (growth C))).eval (All.L x)) := by
  intro V
  have he := (extent_le hL hx A C dual).trans (Nat.mul_le_mul_left _ (from_weight (block_pos hL _ _) hw))
  rw [extra_eval]
  exact hs.2.1.trans ((Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ he)).trans_eq (by
    rw [All.ticks]; ring))

end FourierSchur.PulseSlot.Visit.Printer.SignedRows

end
end

-- Pulse Slot Visit Dual Rows
section

/-! Uniform forward and reverse signed schedules for both orientations.
One row per physical tensor call, even for a compiled inactive branch. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Printer.SignedRows
open Model OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Bank
open PulseGrid PulseCompact
open WithBank (aim aim_le)
variable {A B C σ : ℝ} {dual : Bool} {x : ℕ}

def success (A B C : ℝ) (dual : Bool) (Q : All.clocks B (growth C))
    (x : ℕ) (hx : 0 < upper x) (s : TapeValues A C dual x) :=
  let V := print A C dual Q x
  All.Copies A C (A+1+1) dual Q x s ∧ PerVisit A C dual Q x hx s ∧
  Supplies (All.L x) (All.d x) A C (growth C) dual (All.readTape s) ∧
  V.length + (dagger V).length ≤ 2*(upper x*(clockBudget A C B).eval (All.L x))

theorem two_sizes (A C : ℝ) (hx : 0 < upper x) :
    extent A C false x + extent A C true x =
    slotCount (upper x) (All.L x) (All.d x) A C := by
  rw [extent_eq _ _ _ hx,extent_eq _ _ _ hx]
  rfl

theorem finish {n : ℕ} {T : Circuit n} {Q : All.clocks B (growth C)}
    (hL : 240 ≤ All.L x) (hx : 0 < upper x)
    {s : TapeValues A C dual x}
    (hc : All.Copies A C (A+1+1) dual Q x s) (hv : PerVisit A C dual Q x hx s)
    (hs : Supplies (All.L x) (All.d x) A C (growth C) dual (All.readTape s))
    (ht : signInstalled T (upper x) 0 0 1 (All.L x) (All.d x) A C dual) :
    success A B C dual Q x hx s := by
  obtain ⟨M,hw,V,h,hV,hw',_⟩ := ht
  exact ⟨hc,hv,hs,cost (P:=weightPoly A C +
    PulseSparseSample.weightBudget (growth C) (A+1+1)) hL hx hv hw'⟩

end FourierSchur.PulseSlot.Visit.Printer.SignedRows

end
end

-- Pulse Slot Visit Dual System
section

/-! A fixed-length interaction with the sign and the two's-complement time
both on the input. Include the actual invoice, the reverse, workspace and the
physical signed sample array. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Printer.SignedRows
open Model OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Bank
open PulseGrid PulseCompact
open WithBank (aim aim_le)
variable {A B C σ : ℝ} {dual : Bool} {x : ℕ}

theorem signed_interaction (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    let a := growth C
    let B := Tape.inner (A+1)
    let R := aim A a
    A ≤ R ∧
    ∃ Q : Bool → All.clocks B a, (∀ b, Outputs R C b (Q b)) ∧
    ∃ F G : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < G ∧
      ∀ x, let L := All.L x
           let D := All.d x
           let K := upper x
           let b := interactionBlock K L D
           let z := directFourier b L a (innerGoal R) F s
           let bs := dualList K L D R C
           allSizes R C ≤ L → ∀ hx : 0 < K, 1 ≤ D →
             (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
             ∃ o, ∃ U : Circuit o, (U.length:ℝ) ≤ fourierPrice b L G σ z E ∧
               solved U (interactionGroup K L D) L a (R+1+1+1+1+1) ∧
             ∃ t : ∀ b, TapeValues R C b x,
               (∀ b, success R B C b (Q b) x hx (t b)) ∧
               extent R C false x + extent R C true x = bs.length ∧
               QueryPhysical.squares bs ≤ 4*weightLimit K L R C ∧
               (∀ a ∈ bs, (a:ℝ) ≤ alphabetLimit K L D) ∧
               ∀ k l j : ℕ, k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
               actualPair (reduced (parts U b (controls K L D+1)))
                 (dualSpec (timePrecision L R C) k l j D)
                 (88*ordinaryBound K L R C) (dualSize K L D R C U.length)
                 bs (Real.exp (-R*L)) := by
  intro a B R
  have hR : A ≤ R := aim_le A a
  have hr := hA.trans_le hR
  choose Q hu hq using fun d : Bool => generated A C d
  obtain ⟨F,G,s,E,hF,hG,H⟩ := Visit.concrete_device.{0} hσ hr C
  refine ⟨hR,Q,hu,F,G,s,E,hF,hG,?_⟩
  intro x L D K b z bs hl hx hd hD hK
  have hL := (interaction_ready hl).1
  obtain ⟨o,U,hU,hsol,_⟩ := H L hl K D hx hD hK
  choose t hc hv hs using fun d : Bool => hq d x hL hd hx
  have hw (k l j : ℕ) (hk : k ≤ K) (hl' : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) (d : Bool) :=
    install_signed hr hl hx hD hK hsol hk hl' hj hj' d (hs d)
  have h0 := hw 0 0 1 (Nat.zero_le _) (Nat.zero_le _) le_rfl hd
  obtain ⟨h₁,h₂,_⟩ := dual_bill hL h0
  refine ⟨o,U,hU,hsol,t,fun d => finish hL hx (hc d) (hv d) (hs d) (h0 d),
    ?_,h₁,h₂,fun k l j hk hl' hj hj' => (dual_bill hL (hw k l j hk hl' hj hj')).2.2⟩
  exact (two_sizes R C hx).trans List.length_replicate.symm

end FourierSchur.PulseSlot.Visit.Printer.SignedRows

end
end

-- Pulse Slot Variable Algorithm
section

/-! Algorithm 7.2 with physical masks. The same gate list and adjoint work
for every reference-indexed choice of the two lengths and their embeddings.
All workspace errors, every marked cell and every marked tensor call are included. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open DigitalPulse DigitalPulse.Edge DigitalPulse.Edge.Scanned
open Guard (Trace Certified both_sides)
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact PulseGrid PulseSlot HaarDynamics HaarPulse PulseCoordinate HaarTail HaarPulse.Pulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r p w b q N κ τ M : ℕ} {t δ : ℝ}

variable {j₀ : ℕ} {R₀ : Circuit j₀}
open Arithmetic (work digits stageLoad)
open Guard (device device_cost device_length)
variable {H d : ℕ}
universe u
open Binary.Order (ordered tensor cellOrder logical physical_room inletCount algorithm_cells)
open Binary.Requests (shape loader index)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)

theorem masked_algorithm_7_2 {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ Z : Arithmetic.Request → ℤ, Fast Z ∧
      Uniform parameters (fun i => (shape i).total) (loader Z) ∧
      Uniform parameters (fun i => (shape i).total) (fun i => dagger (loader Z i)) ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K p w b q : ℕ) (L : ℝ) (hrb : 2*(2^w) ≤ b),
      0 < K → ∀ hb : 2 ≤ b, 0 < q → 1 ≤ L →
      7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      ∀ (dual : Bool) (y : PulseChoice) (t : ℝ), |t| ≤ 1 →
      let op := chosen (g:=2^p) (2^w) ⟨p,rfl⟩ dual y
      let d := digits A c L
      let j := work d + ticks d
      let f := initial (p:=p) (w:=w) (K:=K) (2*d) y.2.2.1
      let P := directCharge F B s E b σ (A+1) c L
      ∃ N, ∃ hw : Guard.widthAt b j ≤ N, ∃ T : Circuit N,
        let X := Binary.Order.ordered (Binary.Order.tensor b d) hw T
        let R := Echo.Local.trigger X
        (T.length:ℝ) ≤ P ∧ Guard.Solves hb hw T (Real.exp (-(A+1+c+2)*L)) ∧
        PulseSparsePlace.Controls (Echo.twin X) R ∧ R.length ≤ 30*T.length ∧
      let pre := loader Z (index (2^w) b q d)
      let U := device K b (inletCount (2^w) d) q pre R
      pre.length ≤ stageLoad (2^w) b (2*d) (ticks d) (work d) ∧
      U.length = 2*(SmallUniform.compareDigit (K+b^2) (b^2+1)).length +
        2*pre.length + q*R.length ∧
      ∃ M, ∃ e : Width K p w (2*d) ≤ M, ∃ C : Circuit M,
        Trace U C (2^p) ∧ Trace (dagger U) (dagger C) (2^p) ∧
        Trace R C ((2^p)*q) ∧ Trace (dagger R) (dagger C) ((2^p)*q) ∧
        Trace (dagger X) C ((2^p)*q) ∧ Trace X (dagger C) ((2^p)*q) ∧
        Trace (Echo.Local.selected X) C ((2^p)*q) ∧
        (∃ m ≤ ordinary K p w b q d y, C.length = m + ((2^p)*q)*R.length) ∧
        C.length ≤ ordinary K p w b q d y + (30*(2^p)*q)*⌈P⌉₊ ∧
        (dagger C).length = C.length ∧
        ∀ (I : Type u) (v : I → Bundle p w K), Summable (fun i => ‖(v i).state‖^2) →
          (∀ i, Promise (v i).k (v i).l hrb op q j t (v i).state) →
          let x := fun i => f (v i)
          let z := fun i => f (evolve op t (v i))
          let η := √(∑' i, ‖(v i).state‖^2) * (((2^p:ℕ):ℝ)*Real.exp (-A*L))
          let ef := fun i => ‖defect C e (x i) (z i)‖^2
          let er := fun i => ‖defect (dagger C) e (z i) (x i)‖^2
          (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by

  obtain ⟨Z,hZ,hp,hp',F,B,s,E,hF,hB,H⟩ := Echo.cells hσ hA hc
  refine ⟨Z,hZ,hp,hp',F,B,s,E,hF,hB,?_⟩
  intro K p w b q L hrb hK hb hq hL hL' he hq' dual y t ht op d j f P
  have hr' : 0 < 2^w := by positivity
  obtain ⟨N,hw,T,hpre,hT,hsol,hctrl,hR,hsize,ht₀,_,hpad,_,hcell⟩ :=
    H K (2^p) (2^w) b q L hrb hb hK hr' hq hL hL' he hq'
  let X := Binary.Order.ordered (Binary.Order.tensor b d) hw T
  let R := Echo.Local.trigger X
  let pre := loader Z (index (2^w) b q d)
  let U := device K b (inletCount (2^w) d) q pre R
  let E₀ := cellOrder K (2^w) b d
  let logicalU := logical E₀ hpad U
  have hu := physical_room E₀.symm hpad
  have hmark : Trace U logicalU 1 := Trace.permute _ (Trace.call (T:=U))
  obtain ⟨M,e,C,hV,tu,hv⟩ :=
    physical_scan (p:=p) (w:=w) hrb hb hu logicalU hcell hmark dual y ht (Real.exp_pos _).le
  rw [Nat.mul_one] at tu
  have tv : Trace R C ((2^p)*q) := substitute ht₀ tu
  have hcost : C.length ≤ ordinary K p w b q d y + (2^p)*q*R.length := by
    have ht' : logicalU.length = U.length := Binary.Order.ordered_length E₀.symm hpad U
    rw [ht'] at hV
    exact hV.trans (aux_charge K p w b q d y hpre)
  have hlit := local_marks X
  have tl := substitute hlit.1 tv
  have tr := substitute hlit.2 tv
  rw [Nat.mul_one] at tl tr
  have trev := Guard.inverted tl
  rw [TMAdjoint.involutive] at trev
  refine ⟨N,hw,T,hT,hsol,hctrl,hR,hpre,hsize,M,e,C,tu,Guard.inverted tu,
    tv,Guard.inverted tv,tl,trev,tr,Guard.unmarked tv hcost,
    hcost.trans (Nat.add_le_add_left (local_multiplied hT hR (2^p) q) _),dagger_cost C,?_⟩
  intro I v hsum ha x z η ef er
  have hf (i : I) : ‖defect C e (x i) (z i)‖ ≤ ‖(v i).state‖ * (((2^p:ℕ):ℝ)*Real.exp (-A*L)) := by
    have hs := hv (v i)
    rw [frac,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hs
    exact hs.trans_eq (total_good (k:=(v i).k) (l:=(v i).l) hrb op q j t _ (v i).state
      ((promise_iff (k:=(v i).k) (l:=(v i).l) hrb op q j t (v i).state).mp (ha i)))
  have hi (i : I) : ‖defect (dagger C) e (z i) (x i)‖ ≤ ‖(v i).state‖ * (((2^p:ℕ):ℝ)*Real.exp (-A*L)) :=
    (reverse_defect e C (x i) (z i)).trans_le (hf i)
  exact ⟨compare_reference (v:=fun i => ‖(v i).state‖) (D:=fun i => ‖defect C e (x i) (z i)‖)
      (by positivity) hsum (fun i => ⟨norm_nonneg _,hf i⟩),
    compare_reference (v:=fun i => ‖(v i).state‖) (D:=fun i => ‖defect (dagger C) e (z i) (x i)‖)
      (by positivity) hsum (fun i => ⟨norm_nonneg _,hi i⟩)⟩

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Block
section

/-! Forward error on the full superposition is exactly the quadratic
sum of sector errors. This includes uncomputation of the sector labels. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

open DigitalPulse DigitalPulse.Edge
open DigitalPulse.Edge.Guard (Trace Certified)
open PulseGrid
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {j₀ q : ℕ} {R₀ : Circuit j₀} {δ t : ℝ}

open Control (flat)
open GridFlagAux (turn)

def direct (op : Pulse (2^p) (2^w)) (t : ℝ) (v : Super p w K) : Super p w K :=
  fun i => (op.groupH (occupied i.1.1).card (occupied i.2.1).card).U t (v i)

theorem all_sectors (e : Width K p w κ ≤ M) (C : Circuit M) (h : Trace R₀ C q) (a : Bool) :
    let f := initial (p:=p) (w:=w) (K:=K) κ a
    let F := together (p:=p) (w:=w) (K:=K) κ a
    ∃ N, ∃ j : Width K p w κ ≤ N, ∃ D : Circuit N,
      D.length ≤ 2*chargeTag p w K κ+C.length ∧ Trace R₀ D q ∧
      ∀ x y : Super p w K, ‖defect D j (F x) (F y)‖^2 =
        ∑ i, ‖defect C e (f (enter i (x i))) (f (enter i (y i)))‖^2 := by
  intro f F
  let n := width (Pair p w K)
  let E := turn (flat n M)
  obtain ⟨N,j,D,hD,h',he⟩ := Guard.conjugate (copy_all p w K κ a)
    (Nat.add_le_add_left e n) (Trace.atWires E h)
  rw [Control.place_length] at hD
  refine ⟨N,j,D,hD,h',?_⟩
  intro x y
  rw [he]
  exact join_error marks (marks_inj p w K) (fun i => f (enter i (x i)))
    (fun i => f (enter i (y i))) C e

def massSq (v : Super p w K) := ∑ i, ‖v i‖^2
def sizeOfState (v : Super p w K) := Real.sqrt (massSq v)

theorem massSq_nonneg (v : Super p w K) : 0 ≤ massSq v := by
  unfold massSq
  positivity

theorem size_sq (v : Super p w K) : sizeOfState v ^ 2 = massSq v :=
  Real.sq_sqrt (massSq_nonneg v)

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Coherent
section

/-! One forward circuit and one adjoint on arbitrary superpositions of all
sectors, with no factor depending on the number of sectors in the loss. -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open DigitalPulse DigitalPulse.Edge DigitalPulse.Edge.Scanned
open Guard (Trace Certified both_sides)
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact PulseGrid PulseSlot HaarDynamics HaarPulse PulseCoordinate HaarTail HaarPulse.Pulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r p w b q N κ τ M : ℕ} {t δ : ℝ}

variable {j₀ : ℕ} {R₀ : Circuit j₀}
open Arithmetic (work digits stageLoad)
open Guard (device device_cost device_length)
variable {H d : ℕ}
universe u
open Binary.Order (ordered tensor cellOrder logical physical_room inletCount algorithm_cells)
open Binary.Requests (shape loader index)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)

def fullOrdinary (K p w b q d : ℕ) (y : PulseChoice) :=
  2 * chargeTag p w K (2*d) + ordinary K p w b q d y

theorem coherent_algorithm_7_2 {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ Z : Arithmetic.Request → ℤ, Fast Z ∧
      Uniform parameters (fun i => (shape i).total) (loader Z) ∧
      Uniform parameters (fun i => (shape i).total) (fun i => dagger (loader Z i)) ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K p w b q : ℕ) (L : ℝ) (hrb : 2*(2^w) ≤ b),
      0 < K → ∀ hb : 2 ≤ b, 0 < q → 1 ≤ L →
      7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      ∀ (dual : Bool) (y : PulseChoice) (t : ℝ), |t| ≤ 1 →
      let op := chosen (g:=2^p) (2^w) ⟨p,rfl⟩ dual y
      let d := digits A c L
      let j := work d + ticks d
      let f := together (p:=p) (w:=w) (K:=K) (2*d) y.2.2.1
      let P := directCharge F B s E b σ (A+1) c L
      ∃ N, ∃ hw : Guard.widthAt b j ≤ N, ∃ T : Circuit N,
        let X := Binary.Order.ordered (Binary.Order.tensor b d) hw T
        let R := Echo.Local.trigger X
        (T.length:ℝ) ≤ P ∧ Guard.Solves hb hw T (Real.exp (-(A+1+c+2)*L)) ∧
        PulseSparsePlace.Controls (Echo.twin X) R ∧ R.length ≤ 30*T.length ∧
      let pre := loader Z (index (2^w) b q d)
      let U := device K b (inletCount (2^w) d) q pre R
      pre.length ≤ stageLoad (2^w) b (2*d) (ticks d) (work d) ∧
      U.length = 2*(SmallUniform.compareDigit (K+b^2) (b^2+1)).length +
        2*pre.length + q*R.length ∧
      ∃ M, ∃ e : Width K p w (2*d) ≤ M, ∃ C : Circuit M,
        Trace U C (2^p) ∧ Trace (dagger U) (dagger C) (2^p) ∧
        Trace R C ((2^p)*q) ∧ Trace (dagger R) (dagger C) ((2^p)*q) ∧
        Trace (dagger X) C ((2^p)*q) ∧ Trace X (dagger C) ((2^p)*q) ∧
        Trace (Echo.Local.selected X) C ((2^p)*q) ∧
        (∃ m ≤ fullOrdinary K p w b q d y, C.length = m + ((2^p)*q)*R.length) ∧
        C.length ≤ fullOrdinary K p w b q d y + (30*(2^p)*q)*⌈P⌉₊ ∧
        (dagger C).length = C.length ∧
        ∀ (I : Type u) (v : I → Super p w K), Summable (fun i => sizeOfState (v i)^2) →
          (∀ i (s : Sectors p w K), Promise (occupied s.1.1).card (occupied s.2.1).card hrb op q j t (v i s)) →
          let x := fun i => f (v i)
          let z := fun i => f (direct op t (v i))
          let η := √(∑' i, sizeOfState (v i)^2) * (((2^p:ℕ):ℝ)*Real.exp (-A*L))
          let ef := fun i => ‖defect C e (x i) (z i)‖^2
          let er := fun i => ‖defect (dagger C) e (z i) (x i)‖^2
          (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by

  obtain ⟨Z,hZ,hp,hp',F,B,s,E,hF,hB,H⟩ := masked_algorithm_7_2.{0} hσ hA hc
  refine ⟨Z,hZ,hp,hp',F,B,s,E,hF,hB,?_⟩
  intro K p w b q L hrb hK hb hq hL hL' he hq' dual y t ht op d j f P
  obtain ⟨N,hw,T,hT,hsol,hctrl,hR,hpre,hsize,M,e,C,tu,_,_,_,_,_,_,hm,_,_,hv⟩ :=
    H K p w b q L hrb hK hb hq hL hL' he hq' dual y t ht
  let X := Binary.Order.ordered (Binary.Order.tensor b d) hw T
  let R := Echo.Local.trigger X
  let pre := loader Z (index (2^w) b q d)
  let U := device K b (inletCount (2^w) d) q pre R
  obtain ⟨M',e',D,hD,tD,hE⟩ := all_sectors (K:=K) (p:=p) (w:=w) (κ:=2*d) e C tu y.2.2.1
  have tt : Trace R D ((2^p)*q) := substitute (Guard.device_calls _ _ _ _ _ _) tD
  have hlit := local_marks X
  have tl := substitute hlit.1 tt
  have tr := substitute hlit.2 tt
  rw [Nat.mul_one] at tl tr
  have trev := Guard.inverted tl
  rw [TMAdjoint.involutive] at trev
  obtain ⟨m,hmo,hmc⟩ := hm
  have hcost : D.length ≤ fullOrdinary K p w b q d y + (2^p)*q*R.length := by
    refine hD.trans ?_
    rw [hmc,fullOrdinary,Nat.add_assoc (2*chargeTag p w K (2*d)) (ordinary K p w b q d y)]
    exact Nat.add_le_add_left (Nat.add_le_add_right hmo _) _
  refine ⟨N,hw,T,hT,hsol,hctrl,hR,hpre,hsize,M',e',D,tD,Guard.inverted tD,
    tt,Guard.inverted tt,tl,trev,tr,Guard.unmarked tt hcost,
    hcost.trans (Nat.add_le_add_left (local_multiplied hT hR (2^p) q) _),dagger_cost D,?_⟩
  intro I v hsum ha x z η ef er
  have hf (i : I) : ‖defect D e' (x i) (z i)‖ ≤ sizeOfState (v i) * (((2^p:ℕ):ℝ)*Real.exp (-A*L)) := by
    have hs := (hv (Sectors p w K) (fun r => enter r (v i r))
      (hasSum_fintype _).summable (ha i)).1.2
    simp only [tsum_fintype] at hs
    rw [← Real.sqrt_sq (norm_nonneg _),hE]
    dsimp only [evolve,enter] at hs
    dsimp only [direct,enter,sizeOfState,massSq,op,d]
    exact hs
  have hi (i : I) : ‖defect (dagger D) e' (z i) (x i)‖ ≤ sizeOfState (v i) * (((2^p:ℕ):ℝ)*Real.exp (-A*L)) :=
    (reverse_defect e' D (x i) (z i)).trans_le (hf i)
  exact ⟨compare_reference (v:=fun i => sizeOfState (v i)) (D:=fun i => ‖defect D e' (x i) (z i)‖)
      (by positivity) hsum (fun i => ⟨norm_nonneg _,hf i⟩),
    compare_reference (v:=fun i => sizeOfState (v i)) (D:=fun i => ‖defect (dagger D) e' (z i) (x i)‖)
      (by positivity) hsum (fun i => ⟨norm_nonneg _,hi i⟩)⟩

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Sparse Cap Seed Time
section

/-! Real retained time for Algorithm 7.1. The physical alphabet has size s,
while the width promise and the denominator of the digital evolution are d. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model OriginalAlphabet OriginalAlphabet.Retained
open BitCircuit (code)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open scoped Classical Real
variable {k l s d p w K L : ℕ} {A C a x y : ℝ}

def normalizedTime (s d : ℕ) (y : ℝ) := y * d / s
def paddedTime (s d : ℕ) (x : ℝ) := x * s / d

theorem paddedTime_limit (s d : ℕ) (hx : |x| ≤ 1) :
    |paddedTime s d x| ≤ (s:ℝ)/d := by
  rw [paddedTime,abs_div,abs_mul,Nat.abs_cast,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) hx) (by positivity)

theorem normalizedTime_limit (hs : 1 ≤ s) (hd : 1 ≤ d) (hy : |y| ≤ (s:ℝ)/d) :
    |normalizedTime s d y| ≤ 1 := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [normalizedTime,abs_div,abs_mul,Nat.abs_cast,Nat.abs_cast,div_le_iff₀ hs',one_mul]
  exact (le_div_iff₀ hd').mp hy

theorem paddedTime_normalized (hs : 1 ≤ s) (hd : 1 ≤ d) (y : ℝ) :
    paddedTime s d (normalizedTime s d y) = y := by
  rw [paddedTime,normalizedTime,div_mul_cancel₀ _ (by positivity),mul_div_cancel_right₀ _ (by positivity)]

theorem normalizedTime_padded (hs : 1 ≤ s) (hd : 1 ≤ d) (x : ℝ) :
    normalizedTime s d (paddedTime s d x) = x := by
  rw [paddedTime,normalizedTime,div_mul_cancel₀ _ (by positivity),mul_div_cancel_right₀ _ (by positivity)]

def paddedClock (p s d : ℕ) (y : ℝ) : Bits (2*p+4) :=
  code (ElementaryFixed.quant p (normalizedTime s d y))

theorem paddedClock_read (p s d : ℕ) (y : ℝ) :
    Signed.duration p (paddedClock p s d y) = QueryPrecision.time p (normalizedTime s d y) :=
  Signed.duration_code _

theorem paddedClock_error (p : ℕ) (hs : 1 ≤ s) (hd : 1 ≤ d) (hy : |y| ≤ (s:ℝ)/d) :
    |Signed.duration p (paddedClock p s d y)| ≤ 1 ∧
    |Signed.duration p (paddedClock p s d y) - normalizedTime s d y| ≤ ((2:ℝ)^p)⁻¹ := by
  rw [paddedClock_read]
  have hh := normalizedTime_limit hs hd hy
  exact ⟨QueryPrecision.time_bound p hh, QueryPrecision.time_error p hh⟩

theorem paddedEvolution (dual : Bool) (hs : 1 ≤ s) (hd : 1 ≤ d) (y : ℝ) :
    evolution k l s d dual (normalizedTime s d y) =
      QueryPrecision.evolution (interaction k l s d dual) s y := by
  unfold evolution QueryPrecision.evolution normalizedTime
  have he : -(y*d/(s:ℝ))/d = -y/s := by
    have hd : (d:ℝ) ≠ 0 := by positivity
    field_simp
  rw [he]

theorem paddedEvolution_full (dual : Bool) (hs : 1 ≤ s) (hd : 1 ≤ d) (y : ℝ) (v : State k l s d) :
    (evolution k l s d dual (normalizedTime s d y) v).val =
      QueryPrecision.evolution (fullHamiltonian k l s dual) s y v.val := by
  rw [paddedEvolution dual hs hd,full_evolution]

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Sparse Cap Seed Time Error
section

/-! Rounding costs on the full padded alphabet. Both the alphabet and
the width are exponentially bounded. Their relative order is immaterial. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model OriginalAlphabet OriginalAlphabet.Retained
open BitCircuit (code)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open scoped Classical Real
variable {k l s d p w K L : ℕ} {A C a x y : ℝ}

theorem paddedHamiltonian_bound (k l : ℕ) (dual : Bool) (hL : 240 ≤ L)
    (hs : (s:ℝ) ≤ Real.exp (C*L)) (hd : (d:ℝ) ≤ Real.exp (C*L)) :
    ‖interaction k l s d dual‖ ≤ Real.exp ((4*C+2)*L) := by
  have h2 : (2:ℝ) ≤ Real.exp L := by
    have ht : (240:ℝ) ≤ L := by exact_mod_cast hL
    linarith only [ht,Real.add_one_le_exp (L:ℝ)]
  have he : (s:ℝ)+d ≤ Real.exp L * Real.exp (C*L) :=
    (add_le_add hs hd).trans (by rw [← two_mul]; exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
  refine (original_norm k l s d dual).trans ?_
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul hs he (by positivity)
    (Real.exp_pos _).le) 2).trans_eq ?_
  rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem paddedTime_error (A : ℝ) (dual : Bool) (hL : 240 ≤ L)
    (hs : 1 ≤ s) (hd : 1 ≤ d)
    (hS : (s:ℝ) ≤ Real.exp (C*L)) (hD : (d:ℝ) ≤ Real.exp (C*L))
    (hp : p = timePrecision L A C)
    (hy : |y| ≤ (s:ℝ)/d) (v : State k l s d) :
    let t := Signed.duration p (paddedClock p s d y)
    ‖evolution k l s d dual t v - evolution k l s d dual (normalizedTime s d y) v‖ ≤
      ‖v‖ * Real.exp (-(A+1)*L) := by
  subst p
  dsimp only
  rw [paddedClock_read]
  have hh : IsSelfAdjoint (interaction k l s d dual) := interaction_self k l s d dual
  have he := QueryPrecision.exp_precision (A:=HaarTrace.Op (HaarPair.Space k l s d))
    (H:=interaction k l s d dual) hh (by exact_mod_cast hd : (1:ℝ) ≤ d)
    (A+1) (4*C+2) L (paddedHamiltonian_bound k l dual hL hS hD) (normalizedTime_limit hs hd hy)
  rw [← _root_.sub_apply,mul_comm]
  exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

open Restrict (act)

def paddedAction (dual : Bool) (y : ℝ) (v : Restrict.Raw p w K s d) : Restrict.Raw p w K s d :=
  act dual (normalizedTime s d y) v

theorem paddedAction_sector (dual : Bool) (hs : 1 ≤ s) (hd : 1 ≤ d)
    (y : ℝ) (v : Restrict.Raw p w K s d) (i : Sectors p w K) :
    (paddedAction dual y v i).val =
      QueryPrecision.evolution (fullHamiltonian (occupied i.1.1).card (occupied i.2.1).card s dual)
        s y (v i).val :=
  paddedEvolution_full dual hs hd y (v i)

theorem paddedAction_error {q : ℕ} (A : ℝ) (dual : Bool) (hL : 240 ≤ L)
    (hs : 1 ≤ s) (hd : 1 ≤ d)
    (hS : (s:ℝ) ≤ Real.exp (C*L)) (hD : (d:ℝ) ≤ Real.exp (C*L))
    (hq : q = timePrecision L A C) (t : Bits (2*q+4))
    (v : Restrict.Raw p w K s d) (hy : v ≠ 0 → |y| ≤ (s:ℝ)/d ∧ paddedClock q s d y = t) :
    ‖act dual (Signed.duration q t) v - paddedAction dual y v‖ ≤ ‖v‖ * Real.exp (-(A+1)*L) := by
  by_cases hv : v = 0
  · have hzero (x : ℝ) : act dual x v = 0 := by
      apply norm_eq_zero.mp
      rw [Restrict.act_norm,hv,norm_zero]
    rw [paddedAction,hzero,hzero,sub_zero,norm_zero,hv,norm_zero,zero_mul]
  obtain ⟨hl,ht⟩ := hy hv
  rw [← ht]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (paddedTime_error A dual hL hs hd hS hD hq hl (v i)) 2

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end
