import FourierSchur.MatrixMultiplication.Numerical
import FourierSchur.ExteriorPowers.ExteriorSparseAsk
import FourierSchur.MatrixMultiplication.TreeBound
import FourierSchur.CollectiveSwaps.One
import FourierSchur.ExteriorPowers.ExteriorTintPlace
import FourierSchur.CircuitAssembly.Observer
import FourierSchur.PulseGeneration.Trace
import FourierSchur.ExteriorPowers.ExteriorFlowClockedError
import FourierSchur.CollectiveSwaps.Seed
import FourierSchur.MatrixMultiplication.Device

-- Exterior Sparse Apply
section

/-! One actual row of a sparse routed pulse in the guarded evolution.
Neither the selected directory address nor the word slice, its width,
its exterior support, or its time direction is supplied as a premise.
The two data words may have any numbers of repeated letters. -/
set_option autoImplicit false
set_option maxHeartbeats 236000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 1600
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open Model
open PulseSparse (Frame opened blocked selected key domain occupied actual_addresses)
open PulseSlot.Variable.Flex (asks)
open ExteriorHaar (Register W route routing rawGroups standardHamilton)
open ExteriorFlow (Choice install install_data phase)
open ExteriorFlow.Program (Total grid ready choice)
open HaarDynamics (PulseChoice)
open HaarLoops (States)
open ExteriorTint.Local (Block Data slice good_slice good_prefix)
open ExteriorDual.Sparse (solitary)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n p K k l L t b w : ℕ} {M y ε : ℝ} {U : Circuit (w+1)}

def OnRow (n : ℕ) (cL : PulseSlot.Variable.Frame p 0 K k)
    (cR : PulseSlot.Variable.Frame p 0 K l) (hg : ∃ c : ℕ, 2^p = 2^c)
    (d : Bool) (v : Choice) (G : List (Fin (2^p))) (x : W k l (2^p) 1)
    (U : Circuit (w+1)) (hN : nativeWidth t (b*b) b ≤ w+1)
    (hb : 1+1 ≤ b) (y ε : ℝ) : Prop :=
    let R := routing 1 hg d v
    let Y := rawGroups k l 1 d v G y (route k l R x)
    ∀ (z : Register (2^p) 1) (u : Digits p k) (e : Digits p l),
      (Y z).val (u,e) ≠ 0 →
      ∀ a : Fin (2^p), 0 < HaarTail.routeCount R a (u,e) →
        let Z := phase (standardHamilton k l 1 d v.1 v.2.1 a) (-y) Y
        let r := asks (Ask.masked cL cR v.1 u e)
        ∃ hz : Fits (n*K) z,
          let B := make (fun _ => r) v.2.1 z hz
          blocked B = false ∧
          ∃ (i : Fin (n*K)) (j : ℕ) (A : LocalWord j → Digits p k × Digits p l) (u₀ : LocalWord j)
            (F : ExteriorDual.Modes 1 → Frame p 1 (n*K) K)
            (s : W k l (2^p) 1 →L[ℂ] Block j 1),
            selected B i = true ∧ ((opened B).2.1 i).1 = PulseSparse.key a ∧
            j = HaarTail.routeCount R a (u,e) ∧ j ≤ b*b ∧ Function.Injective A ∧ A u₀ = (u,e) ∧
            Focus B i F ∧ (∀ f, Fits (n*K) (edit z v.2.1 a f)) ∧
            (∀ c, asks (Ask.masked cL cR v.1 (A c).1 (A c).2) = r) ∧
            (∀ f, (F f).q = r ∧ (F f).x = payloads (edit z v.2.1 a f) v.2.1 ∧
              selected (F f) = selected B) ∧
            (∀ φ c f, s φ (c,solitary f) = (φ (edit z v.2.1 a f)).val (A c)) ∧
            (∀ X : Fin (n*K) → Bits (headBits t (b*b)+w),
              let S := resident (j:=j) F i X hN hb y
              let C := advance K p i hN hb (v.1 && d) U
              ‖S (s Y)‖ = ‖s Y‖ ∧
                ‖run C (S (s Y)) - S (s Z)‖ ≤ tariff t (b*b) b ε * ‖s Y‖ ∧
                ‖run (dagger C) (S (s Z)) - S (s Y)‖ ≤ tariff t (b*b) b ε * ‖s Y‖)

theorem guarded_row {r₀ : ℕ} (cL : PulseSlot.Variable.Frame p 0 K k)
    (cR : PulseSlot.Variable.Frame p 0 K l) (hg : ∃ c : ℕ, 2^p = 2^c)
    (d : Bool) (v : Choice) (G : List (Fin (2^p))) (x : W k l (2^p) 1)
    (hx : Supported (r₀*K) x) (hw : r₀ < n)
    (hP : (install k l 1 hg d v).bad (install_data v d) L b M x = 0)
    (hL : 0 < L) (hM : 0 ≤ M) (hMb : M ≤ b)
    (hu : SwapAction U t (b*b) b ε) (hN : nativeWidth t (b*b) b ≤ w+1)
    (hb : 1+1 ≤ b) (hy : |y| ≤ 1) :
    OnRow n cL cR hg d v G x U hN hb y ε := by
  unfold OnRow
  intro R Y z u e hval a ha Z r
  have hk := cL.le
  have hl := cR.le
  have hY : Y ∈ quiet k l p (r₀*K) v.1 :=
    sweep_mem d v G y ((hx.route R).quiet_mem _)
  have hs : Small (r₀*K) (visit v.1 u e) z :=
    Classical.byContradiction fun h => hval (hY z u e h)
  have hs' := visit_card v.1 u e hk hl
  have hcap : r₀*K+K ≤ n*K := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hw
  have hz : Fits (n*K) z := fun f => (hs.fits hs' f).trans hcap
  have hocc : occupied r = occupied (requests K v.1 u e) := Ask.occupied_eq cL cR v.1 u e
  have hc : (domain (payloads z v.2.1) r).card ≤ n*K :=
    (hs.domain_bound hs' v.2.1 r (hocc.trans (requested v.1 u e hk hl))).trans hcap
  have hr : a ∈ occupied r := by
    rw [hocc]
    exact (actual_addresses hk hl R (u,e) a).mpr ha
  obtain ⟨i,hi,hkey,hF⟩ := focus_live hz v.2.1 a r hr hc
  let F := fun f => make (fun _ => r) v.2.1 (edit z v.2.1 a f) (fits_edit hz v.2.1 a r hr hc f)
  obtain ⟨j,T,A,u₀,hj,hT,hI,hA,hreq,hφ⟩ := select_word K v.1 a u e
  let s := slice v.2.1 a z T
  have hread (φ : W k l (2^p) 1) (c : LocalWord j) (f : ExteriorDual.Modes 1) :
      s φ (c,solitary f) = (φ (edit z v.2.1 a f)).val (A c) := hφ _ c
  have hne : s Y ≠ 0 := by
    intro h
    have ht := hread Y u₀ (finSumFinEquiv (z.2 (((v.2.1,a),0),0)))
    rw [h,edit_self,hA] at ht
    exact hval ht.symm
  have hb' : j ≤ b*b := by
    obtain ⟨x',hx',he⟩ := good_prefix hP G y
    have hg' : Y = route k l R x' := he
    have ht := good_slice hL hM (by simpa using hMb : (↑(1:ℕ):ℝ) * M ≤ b) hb hT v.2.1 z hx'
    rw [← sq]
    exact ht.2 (fun h₀ => hne ((congrArg s hg').trans h₀))
  refine ⟨hz,decide_eq_false (Nat.not_lt.mpr hc),i,j,A,u₀,F,s,hi,hkey,hj,hb',hI,hA,hF,
    fits_edit hz v.2.1 a r hr hc,
    fun c => Ask.masked_eq cL cR v.1 _ _ _ _ (hreq c),
    fun f => ⟨rfl,rfl,(hF f).1.selected_eq⟩,hread,fun X => ?_⟩
  exact hF.advance_prefix X hu hN hb hy hL hM hMb hT z hP G

theorem scheduled_row (cL : PulseSlot.Variable.Frame p 0 K k)
    (cR : PulseSlot.Variable.Frame p 0 K l) (hg : ∃ c : ℕ, 2^p = 2^c)
    (d : Bool) (D : Haar.Design (2^p*1)) (ψ : States k l (2^p) 1)
    (steps : Pulse.Word PulseChoice) (hw : steps.length < n) (time : ℝ) (seed : Fin D.n)
    (q : PulseChoice) (G : List (Fin (2^p))) (hL : 0 < L) (hM : 0 ≤ M) (hMb : M ≤ b)
    (hu : SwapAction U t (b*b) b ε) (hN : nativeWidth t (b*b) b ≤ w+1)
    (hb : 1+1 ≤ b) (hy : |y| ≤ 1) :
    let v := choice q
    let x := Duhamel.evolve (E:=Total k l (2^p) 1 D.n)
      (grid k l 1 D.n hg d) steps time (ready d D ψ) seed
    let P := (install k l 1 hg d v).bad (install_data v d) L b M
    OnRow n cL cR hg d v G (x - P x) U hN hb y ε := by
  intro v x P
  have hx : Supported (steps.length*K) x := evolve_supported cL.le cR.le hg d D ψ q steps time seed
  have hP := guard_supported hx hg d v L b M
  exact guarded_row cL cR hg d v G (x - P x) hP.1 hw hP.2 hL hM hMb hu hN hb hy

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Idle
section

/-! Empty data rows in the physical bank need no call-control
oracle. Their native packets use length zero. The payload may carry
an arbitrary coherent combination of the two exterior letters. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1450
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open Model NandCompiler
open PulseSparse (Frame)
open ExteriorTint.Local (Block)
open ExteriorDual
open ExteriorDual.Sparse (part wire image anchored routine_action routine solitary
    singleSet single_woven layer square_pos written_words image_norm)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ShuffleLift (slot slot_run)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {m p K t b w : ℕ}

theorem no_generator (d : Bool) : H 0 1 d = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  rintro ⟨u,c⟩
  change generator d (read v) u c = 0
  simp [generator,lanes]

theorem idle_pulse (d : Bool) (y : ℝ) (f : ExteriorDual.Vector 0 1) : pulse 0 1 d y f = f := by
  let +nondep : NormedAlgebra ℚ (Operator 0 1) := .restrictScalars ℚ ℂ _
  rw [pulse,no_generator]
  have hz : (-Complex.I * (y:ℂ)) • (0 : Operator 0 1) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    simp
  rw [hz,NormedSpace.exp_zero]
  rfl

theorem idle_width (b : ℕ) (f : ExteriorDual.Vector 0 1) : dataWidth b f := by
  intro c _
  apply (SiteWidth.width_iff _ _).mpr
  intro A u i h
  simp [SiteWidth.count] at h

def noLetters : Letters 0 1 := Fin.elim0

def emptyBlock (x : Modes 1 → ℂ) : Block 0 1 := WithLp.toLp 2 (fun z => x (z.2 0))

def idleRow (hN : nativeWidth t (b*b) b ≤ w+1) (hb : 1+1 ≤ b) (y : ℝ) (x : Modes 1 → ℂ) :=
  ∑ a : Modes 1, x a • ket (Fin.cons (!a.val.testBit 0) (rest hN (square_pos hb) hb y noLetters))

theorem idle_image (hN : nativeWidth t (b*b) b ≤ w+1) (hb : 1+1 ≤ b) (y : ℝ)
    (x : Modes 1 → ℂ) :
    image hN (Nat.zero_le _) (square_pos hb) hb y (extract (emptyBlock x)) = idleRow hN hb y x := by
  rw [image,written_words,Finset.sum_eq_single_of_mem noLetters (Finset.mem_univ _)]
  · rw [map_sum,idleRow]
    refine Finset.sum_congr rfl fun a _ => ?_
    have he : extract (emptyBlock x) (noLetters,singleSet a) = x a := by
      rw [← single_woven,extract_exact]
      rfl
    rw [map_smul,he,pin_word]
  intro v _ hv
  exact (hv (funext fun i => Fin.elim0 i)).elim

theorem idle_error {U : Circuit (w+1)} {ε y : ℝ} (hu : SwapAction U t (b*b) b ε)
    (hN : nativeWidth t (b*b) b ≤ w+1) (hb : 1+1 ≤ b) (hy : |y| ≤ 1)
    (d : Bool) (x : Modes 1 → ℂ) :
    let a := wire hN (square_pos hb) hb
    let V := anchored a (routine t (b*b) b d U a)
    let X := idleRow hN hb y x
    ‖run V X - X‖ ≤ tariff t (b*b) b ε * ‖X‖ := by
  intro a V X
  have h := (routine_action hu hN (Nat.zero_le _) (square_pos hb) hb hy
    (extract_supported (emptyBlock x)) (idle_width _ _) d).1
  rw [idle_pulse,idle_image] at h
  exact h

theorem advance_idle {U : Circuit (w+1)} {ε y : ℝ} (hu : SwapAction U t (b*b) b ε)
    (hN : nativeWidth t (b*b) b ≤ w+1) (hb : 1+1 ≤ b) (hy : |y| ≤ 1)
    (B : Frame p 1 m K) (i : Fin m) (X : Fin m → Bits (headBits t (b*b)+w))
    (d : Bool) (x : Modes 1 → ℂ) :
    let Z := slot (layer m K p (headBits t (b*b)+w)) (Sparse.spectator B _)
      (slot (part i _) (outsideRow B X i) (idleRow hN hb y x))
    let V := advance K p i hN hb d U
    ‖run V Z - Z‖ ≤ tariff t (b*b) b ε * ‖Z‖ ∧
      ‖run (dagger V) Z - Z‖ ≤ tariff t (b*b) b ε * ‖Z‖ := by
  intro Z V
  rw [reverse_distance,and_self]
  unfold V Z advance
  rw [slot_run,slot_run,← map_sub,← map_sub]
  simp only [LinearIsometry.norm_map]
  exact idle_error hu hN hb hy d x

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Paid
section

/-! Sparse bank pricing on the literal sweep used by the local action
lemmas. The polynomial accounts for both routing networks, the
ordinary gates inside every row and the sum of squared dimensions of
all the retained exchange calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open Model Model.Generation EffectiveLibraryBits
open SmallEraseTM (parameters)
open DigitalPulse.Edge
open DigitalPulse.Edge.Dispatch.Coordinate.Inline.Rates (sorter)
open ExteriorDual
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open QueryPhysical (Billed squares)
variable {N F P T B W : ℕ → ℕ} {K n t p b R : ℕ}

theorem cycle_print {V : ∀ z, Circuit (W z+1)}
    (hn : Fast N) (hk : Fast F) (hp : Fast P) (ht : Fast T) (hb : Fast B) (hw : Fast W)
    (hn₁ : ∀ z, 0<N z) (hk₁ : ∀ z, 0<F z)
    (hu : Uniform parameters _ V) (dual : Bool)
    (hN : ∀ z, nativeWidth (T z) (B z*B z) (B z) ≤ W z+1)
    (hB : ∀ z, 1+1 ≤ B z) :
    let S := fun z => Sparse.span (N z*F z) (F z) (P z) (headBits (T z) (B z*B z)+W z)
    let C := fun z => cycleRows (N z) (F z) (P z) (hN z) (hB z) dual (V z)
    Fast S ∧ Uniform parameters S C ∧ Uniform parameters S (fun z => dagger (C z)) := by
  simp only [cycle_rows]
  exact Sparse.dispatch_print hn hk hp ht hb hw hn₁ hk₁ hu dual hN hB

def sweepBill {α : Type} [CommSemiring α] (r : α) :=
  2*(r+1)*Directory.toll r + r*((2*r+r*r*(r+3)+4)+2) + r*r*r^2

def sweepPolynomial : Polynomial ℕ := sweepBill Polynomial.X

theorem sweepPolynomial_eval (r : ℕ) : sweepPolynomial.eval r = sweepBill r := by
  unfold sweepPolynomial sweepBill Directory.toll sorter
  simp

theorem sweep_bound (hn : n ≤ R) (hb : b ≤ R) (ht : t ≤ R) :
    K*Sparse.fee n R (2*b+b*b*(t+3)+4) + squares (List.replicate (n*K*b) b) ≤
      K*sweepPolynomial.eval R := by
  rw [PulseSlot.Visit.parts_weight,sweepPolynomial_eval,sweepBill,
    show n*K*b*b^2 = K*(n*b*b^2) by ring,Nat.mul_add K (_+_) (R*R*R^2)]
  unfold Sparse.fee
  gcongr

theorem cycle_billed (D : ∀ z, Circuit (W z+1)) (hK : 0 < K)
    (hw : PulseRoute.widthN (n*K+K) ≤ R) (hp : p+1 ≤ R)
    (hn : n ≤ R) (hbr : b ≤ R) (htr : 32*t ≤ R)
    (ht : 1 ≤ t) (he : (b:ℝ) ≤ Real.exp t)
    (hN : nativeWidth (32*t) (b*b) b ≤ W (Nat.pair b t)+1) (hb : 1+1 ≤ b)
    (dual : Bool) (A : ℕ) :
    let U := D (Nat.pair b t)
    let V := cycleRows n K p hN hb dual U
    let calls := List.replicate (n*K*b) b
    ∃ g, V.length = g + (n*K*b)*U.length ∧
      g + squares calls ≤ K*sweepPolynomial.eval R ∧
      Billed (MainSwap.library D t A) V g calls ∧
      Billed (MainSwap.library D t A) (dagger V) g calls := by
  intro U V calls
  obtain ⟨h,_,g,hg,hl⟩ := cycle_cost hK hw hp hN hb dual U
  exact ⟨g,hl,(Nat.add_le_add_right hg _).trans (sweep_bound hn hbr htr),
    ExteriorFlow.Program.trace_bill (D:=D) (R:=A) ht le_rfl (by omega : 1 ≤ b) he h hl⟩

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Dock
section

/-! The query tape and the compressed directory share exactly their
request wires. Preparing and erasing the tape preserves every other
directory bit, including an arbitrary current one-mode payload. -/
set_option autoImplicit false
set_option maxHeartbeats 234000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed.Ask
open Model Model.Generation
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_lt)
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory (prefixSize prefix_fast)
open DigitalPulse.Edge.Directory.Feed (ports initial)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd)
open OriginalAlphabet.GroupFlat (words state cell front get)
open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (asks)
open PulseSparse (Frame support codeQ)
open ExteriorDual.Sparse (directoryBits fits_payload)
open NandCompiler (ket zeros join left right join_left join_right)
open SmallEraseTM (parameters)
open BinaryQFT (localLayout layout_active)
open Control (place place_length pack pack_left pack_right)
open scoped Classical
variable {K m p : ℕ}

abbrev lead (K p : ℕ) := base K p + 1
abbrev room (m K p : ℕ) := lead K p + (directoryBits m K p + width K p)
def point (m K p j : ℕ) :=
  if j < lead K p + prefixSize K p then j else lead K p + (directoryBits m K p + j)

theorem prefix_le (m K p : ℕ) : prefixSize K p ≤ directoryBits m K p := by
  have h := fits_payload m K p
  unfold ExteriorDual.Sparse.offset ExteriorDual.Sparse.headEnd at h
  omega

theorem length_le (K p : ℕ) : lead K p + prefixSize K p ≤ width K p := by
  unfold width lead base OriginalAlphabet.GroupFlat.width SmallUniform.flatWidth SmallUniform.scratchSize
  omega

def route (m K p : ℕ) : Fin (width K p) ↪ Fin (room m K p) where
  toFun j := ⟨point m K p j.val,by
    have := prefix_le m K p
    unfold point room
    split <;> omega⟩
  inj' := by
    intro i j h
    have he : point m K p i.val = point m K p j.val := congrArg Fin.val h
    have := prefix_le m K p
    apply Fin.ext
    unfold point at he
    split_ifs at he <;> omega

def header (u : Initial p 0 K) : Bits (lead K p) :=
  fun j => if j.val < Directory.Feed.ports K p then words (initial u) j.val else false

def plate (u : Initial p 0 K) (a : Frame p 1 m K) : Bits (room m K p) :=
  join (header u) (join (page a) (zeros (width K p)))

theorem plate_at (u : Initial p 0 K) (a : Frame p 1 m K) :
    plate u a ∘ route m K p = tape u (words (codeQ a.q)) := by
  funext j
  rw [Function.comp_apply,plate]
  by_cases hi : j.val < lead K p
  · let i : Fin (lead K p) := ⟨j.val,hi⟩
    have he : route m K p j = left _ _ i := by
      apply Fin.ext
      change point m K p j.val = j.val
      exact if_pos (by omega)
    erw [he,join_left,header,tape,state,OriginalAlphabet.GroupFlat.cell,if_pos hi,OriginalAlphabet.GroupFlat.front]
    change (if j.val < Directory.Feed.ports K p then _ else _) = _
    split
    · rfl
    · simp [OriginalAlphabet.GroupFlat.get]
  by_cases hj : j.val < lead K p + prefixSize K p
  · have hp := prefix_le m K p
    let i : Fin (directoryBits m K p) := ⟨j.val - lead K p,by omega⟩
    have hm : i.val < prefixSize K p := by change j.val - lead K p < _; omega
    have he : route m K p j = right (lead K p) _ (left _ _ i) := by
      apply Fin.ext
      change point m K p j.val = lead K p + (j.val - lead K p)
      rw [point,if_pos hj,Nat.add_sub_of_le (le_of_not_gt hi)]
    erw [he,join_right,join_left,page,state,OriginalAlphabet.GroupFlat.cell,if_pos (by omega),OriginalAlphabet.GroupFlat.front,if_pos hm,tape,state,OriginalAlphabet.GroupFlat.cell,if_neg hi,OriginalAlphabet.GroupFlat.get,if_pos hm]
    rfl
  have he : route m K p j = right (lead K p) _ (right (directoryBits m K p) _ j) :=
    Fin.ext (if_neg hj)
  have hm : ¬ j.val - lead K p < prefixSize K p := by omega
  erw [he,join_right,join_right,tape,state,OriginalAlphabet.GroupFlat.cell,if_neg hi,OriginalAlphabet.GroupFlat.get,if_neg hm]
  rfl

theorem unchanged (u : Initial p 0 K) (a b : Frame p 1 m K) (hab : a.x = b.x)
    (j : Fin (room m K p)) (hj : ∀ i, route m K p i ≠ j) :
    plate u a j = plate u b j := by
  unfold plate
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin (lead K p) ⊕ Fin (directoryBits m K p + width K p)
    ≃ _).surjective j
  cases j with
  | inl i => erw [join_left,join_left]
  | inr j =>
    erw [join_right,join_right]
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin (directoryBits m K p) ⊕ Fin (width K p) ≃ _).surjective j
    cases j with
    | inr i => erw [join_right,join_right]
    | inl i =>
      have hi : ¬ i.val < prefixSize K p := by
        intro h
        have hw := length_le K p
        apply hj ⟨lead K p + i.val,by omega⟩
        apply Fin.ext
        change point m K p (lead K p + i.val) = lead K p + i.val
        exact if_pos (by omega)
      erw [join_left,join_left]
      simp only [page,state,OriginalAlphabet.GroupFlat.cell,OriginalAlphabet.GroupFlat.front,hi,if_false,Directory.saved,PulseSparse.stored,hab]

def dock (m K p : ℕ) := place (localLayout (route m K p)) (circuit K p)

def restBits (u : Initial p 0 K) (a : Frame p 1 m K) :=
  fun j => plate u a (localLayout (route m K p) (.inr j))

theorem dock_split (u : Initial p 0 K) (a : Frame p 1 m K) :
    plate u a =
      pack (localLayout (route m K p)) (restBits u a) (tape u (words (codeQ a.q))) := by
  funext i
  obtain ⟨j,rfl⟩ := (localLayout (route m K p)).surjective i
  cases j with
  | inl j =>
    rw [pack_left,layout_active]
    exact congrFun (plate_at u a) j
  | inr j => exact (pack_right (localLayout (route m K p)) (restBits u a) (tape u (words (codeQ a.q))) j).symm

theorem dock_run (u : Initial p 0 K) (a : Frame p 1 m K) (ha : a.q = emptyRequests p K false) :
    run (dock m K p) (ket (plate u a)) =
      ket (plate u (⟨a.x,asks u,a.bound⟩ : Frame p 1 m K)) := by
  let b : Frame p 1 m K := ⟨a.x,asks u,a.bound⟩
  have he : restBits u a = restBits u b := by
    funext j
    refine unchanged u a b rfl _ fun i e => ?_
    rw [← layout_active] at e
    cases (localLayout (route m K p)).injective e
  rw [dock_split u a,dock_split u b,ha,empty_code,he]
  exact GridFlagAux.place_ket _ _ _ _ _ (run_tape u)

theorem dock_back (u : Initial p 0 K) (a : Frame p 1 m K) (ha : a.q = emptyRequests p K false)
    (r : PulseSparse.Requests p K) (hr : r = asks u) :
    run (dagger (dock m K p)) (ket (plate u (⟨a.x,r,a.bound⟩ : Frame p 1 m K))) =
      ket (plate u a) := by
  rw [hr,← dock_run u a ha,run_dagger,LinearIsometryEquiv.symm_apply_apply]

theorem dock_cost (m K p : ℕ) : (dock m K p).length ≤ 12*(2+4*(p+1)*K)+(K*(p+1)+1) := by
  rw [dock,place_length]
  exact cost K p

variable {D P M : ℕ → ℕ}

theorem room_fast (hm : Fast M) (hk : Fast D) (hp : Fast P) :
    Fast (fun z => room (M z) (D z) (P z)) :=
  fadd (fadd (base_fast hk hp) (fast_const 1))
    (fadd (Directory.room_fast hm hk hp (fast_const 1))
      (SmallUniform.flatWidth_fast (base_fast hk hp) (prefix_fast hk hp) (Directory.Feed.fee_fast hk hp)))

theorem point_fast (hm : Fast M) (hk : Fast D) (hp : Fast P) :
    Fast (fun z : ℕ × ℕ => point (M z.1) (D z.1) (P z.1) z.2) := by
  have h := fast_id (α:=ℕ × ℕ)
  have i := (fadd (base_fast hk hp) (fast_const 1)).comp h.fst
  have j := (Directory.room_fast hm hk hp (fast_const 1)).comp h.fst
  exact A2TM.choose (nat_lt.comp (h.snd.pair (fadd i ((prefix_fast hk hp).comp h.fst))))
    h.snd (fadd i (fadd j h.snd))

theorem dock_uniform (hm : Fast M) (hk : Fast D) (hp : Fast P) :
    Uniform parameters (fun z => room (M z) (D z) (P z)) (fun z => dock (M z) (D z) (P z)) := by
  unfold dock
  exact Rewire.uniform (M:=fun z => room (M z) (D z) (P z)) (uniform hk hp)
    (fun z => localLayout (route (M z) (D z) (P z))) id (SmallUniform.binary_k _) _
    (room_fast hm hk hp) (fun _ => rfl)
    (fun z => point (M z) (D z) (P z)) (point_fast hm hk hp)
    (fun z i => by rw [layout_active]; rfl)

end FourierSchur.ExteriorJoin.Indexed.Ask

end
end

-- Exterior Flow Sparse Signed
section

/-! The data rotation, exchange sign and unrotation share the same
physical storage. For both signs, identify an actual forward input with
the same error, the same norm, and one row group left for the next sweep. -/
set_option autoImplicit false
set_option maxHeartbeats 236000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 1700
noncomputable section
namespace FourierSchur.ExteriorFlow.Program.Directory
open Model (Circuit Bits Space dagger dagger_cost)
open ExteriorHaar (W route rawGroups)
open ExteriorJoin.Indexed (Supported wrap wrap_bound wrap_defect size parked input)
open OriginalAlphabet.PulseAddress (total)
open PulseSparse (Requests)
open PulseSlot.Variable (Frame)
open HaarDynamics (PulseChoice)
open DigitalPulse.Edge.Guard (Trace primitive inverted)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {a k l K j L w n M s : ℕ}

def marked (a K j m w n : ℕ) (dual : Bool) (q : PulseChoice)
    (U : Circuit (size a K j m K w n)) :=
  let V := wrap a K j m K w n dual (choice q) U
  if reverse q then dagger V else V

theorem marked_trace {m : ℕ} {F : Circuit M} {U : Circuit (size a K j m K w n)}
    (dual : Bool) (q : PulseChoice) (hU : Trace F U s) :
    let V := marked a K j m w n dual q U
    (Trace F V s ∨ Trace (dagger F) V s) ∧ V.length ≤ U.length+2*K*(j+41) := by
  let S := ExteriorJoin.Indexed.start a K j m K w n dual (choice q)
  have ht : Trace F (wrap a K j m K w n dual (choice q) U) s := by
    have h := Trace.join (Trace.join (primitive F S) hU) (primitive F (dagger S))
    rw [zero_add,add_zero] at h
    exact h
  have hsize := wrap_bound a K j m K w n dual (choice q) U
  dsimp only [marked]
  split
  · exact ⟨Or.inr (inverted ht),(dagger_cost _).trans_le hsize⟩
  exact ⟨Or.inl ht,hsize⟩

attribute [local irreducible] ExteriorFlow.phase ExteriorJoin.Indexed.Supported ExteriorFlow.install ExteriorHaar.route parked input Model.run wrap generator ExteriorHaar.rawGroups
theorem marked_run (hL : 0 < L) (hg : ∃ b : ℕ, 2^j = 2^b)
    (dual : Bool) (q : PulseChoice) (R : Bool → Requests j K)
    (X : Bool → Fin (banks L K) → Bits w) (c : PulseSlot.Variable.Frame j 0 K k) (f : PulseSlot.Variable.Frame j 0 K l)
    (b : Bits a) (U : Circuit (size a K j (banks L K) K w n))
    (G : List (Fin (2^j))) (hG : G.Nodup) (hfull : ∀ i, i ∈ G) (t : ℝ)
    (x : W k l (2^j) 1) (hx : ExteriorJoin.Indexed.Supported ((total L-1)*K) x)
    (hP : discard k l 1 hg dual L q x = 0) :
    let V := marked a K j (banks L K) w n dual q U
    let J := parked n b R X c f
    let I := input n b R X c f
    let B := generator k l (2^j) 1 dual (choice q)
    let T := route k l (ExteriorTint.basis j 0 dual (choice q))
    ∃ z : W k l (2^j) 1, ExteriorJoin.Indexed.Supported (total L*K) z ∧
      discard k l 1 hg dual L q z = 0 ∧ ‖z‖ = ‖x‖ ∧
      ‖Model.run V (J x) - J (ExteriorFlow.phase B (-(signed q t)) x)‖ =
      ‖Model.run U (I (T z)) - I (rawGroups k l 1 dual (choice q) G t (T z))‖ := by
  intro V J I B T
  by_cases h : reverse q = true
  · let y := ExteriorFlow.phase B (- -t) x
    obtain ⟨hs,hp,hn,he⟩ := step_space hL c.le f.le hg dual q x hx hP (-t)
    have hi : ExteriorFlow.phase B (-t) y = x := by
      rw [neg_neg (-t)] at he
      exact he
    refine ⟨y,hs,hp,hn,?_⟩
    rw [signed,if_pos h]
    unfold V marked
    rw [if_pos h,Model.run_dagger,← LinearIsometryEquiv.norm_map (Model.run
      (wrap a K j (banks L K) K w n dual (choice q) U)) (_ - _),map_sub,
      LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
    have hr := wrap_defect R X c f b dual (choice q) U G hG hfull t y
    exact (congrArg (fun u => ‖Model.run (wrap a K j (banks L K) K w n dual (choice q) U)
      (J y) - J u‖) hi.symm).trans hr
  refine ⟨x,hx.mono (Nat.mul_le_mul_right _ (Nat.sub_le _ _)),hP,rfl,?_⟩
  rw [signed,if_neg h]
  unfold V marked
  rw [if_neg h]
  exact wrap_defect R X c f b dual (choice q) U G hG hfull t x

end FourierSchur.ExteriorFlow.Program.Directory

end
end

-- Exterior Sparse Window
section

/-! The actual address of a nonempty physical row determines an
injective set of input labels. The very same labels read the input
and output coefficients at adjacent prefixes of the physical sweep. -/
set_option autoImplicit false
set_option maxHeartbeats 229000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1600
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open Model
open PulseSparse (Frame selected key opened selected_iff opened_rep actual_addresses)
open PulseSlot.Variable.Flex (asks)
open ExteriorHaar (Register W route routing rawGroups standardHamilton)
open ExteriorFlow (Choice install install_data phase)
open ExteriorTint.Local (Block)
open ExteriorDual (Modes)
open ExteriorDual.Sparse (solitary)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n m p K k l L j t b w : ℕ} {M y ε : ℝ} {U : Circuit (w+1)}

def window (I : LocalWord j × Modes 1 → Label p m k l) (f : Label p m k l → ℂ) : Block j 1 :=
  WithLp.toLp 2 (fun z => f (I (z.1,z.2 0)))

theorem edits_injective (z : Register (2^p) 1) (q : Bool) (a : Fin (2^p)) :
    Function.Injective (edit z q a) := by
  intro x y h
  have e := congrArg (fun u : Register (2^p) 1 => u.2 (((q,a),0),0)) h
  simp only [edit,if_true] at e
  exact finSumFinEquiv.symm.injective e

theorem frame_ext {A B : Frame p 1 m K} (hx : A.x = B.x) (hq : A.q = B.q) : A = B := by
  cases A
  cases B
  dsimp only at hx hq
  cases hx
  cases hq
  rfl

theorem window_step {r₀ : ℕ} (cL : PulseSlot.Variable.Frame p 0 K k)
    (cR : PulseSlot.Variable.Frame p 0 K l) (hg : ∃ c : ℕ, 2^p = 2^c)
    (d : Bool) (v : Choice) (x : W k l (2^p) 1)
    (hx : Supported (r₀*K) x) (hw : r₀ < n)
    (hP : (install k l 1 hg d v).bad (install_data v d) L b M x = 0)
    (hL : 0 < L) (hM : 0 ≤ M) (hMb : M ≤ b)
    (hu : SwapAction U t (b*b) b ε) (hN : nativeWidth t (b*b) b ≤ w+1)
    (hb : 1+1 ≤ b) (hy : |y| ≤ 1) (i : Fin (n*K)) (E : Label p (n*K) k l) :
    let R := routing 1 hg d v
    let B := desk cL cR v E
    let rows := line (m:=n*K) cL cR v d y (route k l R x)
    selected B i = true → rows i.val E ≠ 0 →
    ∃ (a : Fin (2^p)) (j : ℕ) (I : LocalWord j × Modes 1 ↪ Label p (n*K) k l)
        (F : Modes 1 → Frame p 1 (n*K) K),
      address B i = some a ∧ j = HaarTail.routeCount R a E.2 ∧ j ≤ b*b ∧
      E ∈ Set.range I ∧ Focus B i F ∧
      (∀ z, desk cL cR v (I z) = F z.2) ∧
      ∀ X : Fin (n*K) → Bits (headBits t (b*b)+w),
        let S := resident (j:=j) F i X hN hb y
        let C := advance K p i hN hb (v.1 && d) U
        let A := window I (rows i.val)
        let Z := window I (rows (i.val+1))
        ‖S A‖ = ‖A‖ ∧
        ‖run C (S A) - S Z‖ ≤ tariff t (b*b) b ε * ‖A‖ ∧
        ‖run (dagger C) (S Z) - S A‖ ≤ tariff t (b*b) b ε * ‖A‖ := by
  intro R B rows hi hv
  obtain ⟨_,a,ha,hkey⟩ := (selected_iff B i).mp hi
  have he : PulseSparse.occupied B.q = PulseSparse.occupied (PulseSparse.requests K (R.which,E.2)) :=
    Ask.occupied_eq cL cR v.1 E.2.1 E.2.2
  have hr : 0 < HaarTail.routeCount R a E.2 := by
    rw [he] at ha
    exact (actual_addresses cL.le cR.le R E.2 a).mp ha
  let G := before B i.val
  let Y := rawGroups k l 1 d v G y (route k l R x)
  let Z := phase (standardHamilton k l 1 d v.1 v.2.1 a) (-y) Y
  have h := guarded_row cL cR hg d v G x hx hw hP hL hM hMb hu hN hb hy
  unfold OnRow at h
  dsimp only at h
  obtain ⟨_,_,i',j,A,u₀,F,s,_,hk,hj,hb',hI,hA,hF,hfit,hreq,hframe,hread,herr⟩ :=
    h E.1.val E.2.1 E.2.2 hv a hr
  have hi' : i' = i := (opened_rep B).unique i' i a hk hkey
  subst i'
  have hfocus : Focus B i F := hF
  let I : LocalWord j × Modes 1 ↪ Label p (n*K) k l :=
    { toFun := fun z => (⟨edit E.1.val v.2.1 a z.2,hfit z.2⟩,A z.1)
      inj' := fun _ _ h₁ => Prod.ext (hI (congrArg Prod.snd h₁))
        (edits_injective _ _ _ (congrArg (fun e => e.1.val) h₁)) }
  have hseed : E ∈ Set.range I := by
    refine ⟨(u₀,finSumFinEquiv (E.1.val.2 (((v.2.1,a),0),0))),Prod.ext (Subtype.ext ?_) hA⟩
    exact edit_self _ _ _
  have hd (z : LocalWord j × Modes 1) : desk cL cR v (I z) = F z.2 :=
    frame_ext (hframe z.2).2.1.symm ((hreq z.1).trans (hframe z.2).1.symm)
  have same (z : LocalWord j × Modes 1) (j : ℕ) :
      before (desk cL cR v (I z)) j = before B j := by
    rw [hd]
    exact (hfocus z.2).1.before_eq _
  have had := (address_spec B i a).mpr ⟨hi,hkey⟩
  refine ⟨a,j,I,F,had,hj,hb',hseed,hfocus,hd,?_⟩
  have field_const (f : ExteriorTint.Local.Field 1) : f = solitary (f 0) :=
    funext fun l => congrArg f (show l = 0 from Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ l.isLt)))
  have h₀ : window I (rows i.val) = s Y := by
    apply PiLp.ext
    rintro ⟨u,f⟩
    change line cL cR v d y (route k l R x) i.val (I (u,f 0)) = s Y (u,f)
    rw [line,same]
    exact (hread Y u (f 0)).symm.trans (congrArg (fun b => s Y (u,b)) (field_const f).symm)
  have h₁ : window I (rows (i.val+1)) = s Z := by
    apply PiLp.ext
    rintro ⟨u,f⟩
    change line cL cR v d y (route k l R x) (i.val+1) (I (u,f 0)) = s Z (u,f)
    rw [line,same,before_live B i a had]
    exact (hread Z u (f 0)).symm.trans (congrArg (fun b => s Z (u,b)) (field_const f).symm)
  rw [h₀,h₁]
  exact herr

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Flow Sparse Clocked
section

/-! From the actual reversible clock loader to the two physical sparse
banks. All row estimates are consumed in the forward direction, even at
adjoint marks of G.1. -/
set_option autoImplicit false
set_option maxHeartbeats 237000
set_option maxRecDepth 8300
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 1800
noncomputable section
namespace FourierSchur.ExteriorFlow.Program.Directory
open Model (Circuit Bits Space dagger)
open ExteriorHaar (W route rawGroups)
open ExteriorJoin.Indexed (Supported size parked input viewWidth idle idle_distance emptyRequests)
open OriginalAlphabet.PulseAddress (total accuracy)
open OriginalAlphabet.PulseAddress.Bank.All
open PulseSlot.Variable (Frame)
open HaarDynamics (PulseChoice chosen_count)
open HaarLoops (States)
open HaarFinalParam (cut bits)
open PulseGrid (quality evolutionReady)
open PaddedPhysical (SetZero blockHamiltonian countPower)
open NandCompiler (ket zeros)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {A C R B a G : ℝ} {dual : Bool} {x K j p k l w n h : ℕ}

def store (L w : ℕ) (c : PulseSlot.Variable.Frame j 0 K k) (f : PulseSlot.Variable.Frame j 0 K l) :=
  idle (m:=banks L K) (emptyRequests j K) (fun _ _ => zeros w) c f

def sparse (K j w n p h : ℕ) (i : Fin (digits A C x)) (u : Fin (outer R a dual x))
    (Q : Circuit (width A C R B a dual x))
    (U : PulseChoice → Circuit (size (2*p+4) K j (banks (L x) K) K w n)) :=
  clocked (B:=B) i u Q p (viewWidth K j (banks (L x) K) K w) n h (fun z =>
    let q := OriginalAlphabet.PulseAddress.choice (L x) z
    marked (2*p+4) K j (banks (L x) K) w n dual q (U q))

theorem sparse_dims (hK : K ≤ 2^bits (L x) countPower (d x)) :
    2^bits (L x) countPower (d x) = Moments.groupCount K (bits (L x) countPower (d x)) ∧
      1 = Moments.groupSize K (bits (L x) countPower (d x)) := by
  have h := Moments.sparse_group_size hK
  have he := Moments.group_partition K (bits (L x) countPower (d x))
  rw [h,mul_one] at he
  exact ⟨he.symm,h.symm⟩

attribute [local irreducible] Model.run ExteriorJoin.Indexed.Supported ExteriorJoin.Indexed.input
  ExteriorJoin.Indexed.idle ExteriorHaar.route ExteriorHaar.rawGroups ExteriorFlow.install Moments.groupBits HaarFinalParam.bits Nat.clog marked
theorem sparse_error
    (hj : j = bits (L x) countPower (d x)) (hK : K ≤ 2^j)
    (hL : evolutionReady a (accuracy B a) (L x)) (ha : (HaarFinalParam.power countPower:ℝ) ≤ a)
    (hB : 0 < B) (hd : 1 ≤ d x) (hd' : (d x:ℝ) ≤ Real.exp (a*L x))
    (hG : 128*(a+1) ≤ G) (D : Haar.Design (2^j*1))
    (hD : D.Good (4*cut (L x) countPower) (Real.exp (-(G*cut (L x) countPower*L x))))
    (tags : Fin D.n → Bits h) (htags : Function.Injective tags)
    (i : Fin (digits A C x)) (u : Fin (outer R a dual x))
    {Q : Circuit (width A C R B a dual x)} {s : Fin (cells A C R a dual x) → ℝ}
    (hs : Reads A C R B a dual x s)
    (hq : Model.run Q (ket (zeros _)) = ket (Timer.tape (ticks B a x) s))
    (hp : ticks B a x+1 ≤ p) (c : PulseSlot.Variable.Frame j 0 K k) (f : PulseSlot.Variable.Frame j 0 K l)
    (U : PulseChoice → Circuit (size (2*p+4) K j (banks (L x) K) K w n))
    (order : List (Fin (2^j))) (horder : order.Nodup) (hfull : ∀ z, z ∈ order)
    (hU : ∀ (q : PulseChoice) (v : ℝ), |v| ≤ 1 → PulseCompact.clock (ticks B a x) v = v →
      ∀ z : W k l (2^j) 1, ExteriorJoin.Indexed.Supported (total (L x)*K) z →
      discard k l 1 ⟨j,rfl⟩ dual (L x) q z = 0 →
      let b := BitCircuit.code (ElementaryFixed.quant p (v/2))
      let I := input n b (emptyRequests j K) (fun _ _ => zeros w) c f (m:=banks (L x) K)
      let y := route k l (ExteriorTint.basis j 0 dual (choice q)) z
      let ε := Real.exp (-(quality ((accuracy B a+1)+1) a countPower+1)*L x)
      ‖Model.run (U q) (I y) - I (rawGroups k l 1 dual (choice q) order (v/2) y)‖ ≤ ε * ‖z‖)
    (ψ : States k l (2^j) 1) (hψ : SetZero ψ) (hn : ‖ψ‖ = 1) :
    let E := Control.flat (width A C R B a dual x + (2*p+4) + viewWidth K j (banks (L x) K) K w+n) h
    let J := encoded (p:=p) (m:=n) dual D E tags (zeros _) (store (L x) w c f)
    let S := sparse (B:=B) K j w n p h i u Q U
    let y := QueryPrecision.evolution (blockHamiltonian k l (2^j*1) dual) (2^j*1:ℕ) (angle i u) ψ
    ‖Model.run S (J ψ) - J y‖ ≤ Real.exp (-B*L x) ∧
    ‖Model.run (dagger S) (J y) - J ψ‖ ≤ Real.exp (-B*L x) := by
  intro E J S y
  have hdims := sparse_dims (x:=x) (K:=K) (by rwa [← hj])
  have hg : 2^j = Moments.groupCount K (bits (L x) countPower (d x)) := by rw [hj,hdims.1]
  have hf := idle_distance (m:=banks (L x) K) (emptyRequests j K) (fun _ _ => zeros w) c f
  refine clocked_error (P:=ExteriorJoin.Indexed.Supported ((total (L x)-1)*K)) (m:=n) hg hdims.2 hL ha hB hd hd' hG D hD
    (by simpa using c.le.trans hK) (by simpa using f.le.trans hK) tags htags i u hs hq hp
    (store (L x) w c f) hf
    (fun r => let q := OriginalAlphabet.PulseAddress.choice (L x) r
              marked (2*p+4) K j (banks (L x) K) w n dual q (U q))
    (fun ψ y u i hi z q => prefix_space c.le f.le (chosen_count hg) dual D ψ (L x) y u i hi z q)
    ?_ ψ hψ hn
  intro r _ v hv ht q loc ε z hz hgood
  obtain ⟨z',hz',hgood',hn',he⟩ := marked_run (K:=K) (L:=L x) (Nat.succ_pos _) (chosen_count hg)
    dual q (emptyRequests j K) (fun _ _ => zeros w) c f
    (BitCircuit.code (ElementaryFixed.quant p (v/2))) (U q) order horder hfull (v/2) z hz hgood
  exact he.trans_le ((hU q v hv ht z' hz' hgood').trans_eq (congrArg (fun a => ε*a) hn'))

end FourierSchur.ExteriorFlow.Program.Directory

end
end

-- Exterior Sparse Resident
section

/-! The representative chosen for a coherent column fixes all the
unused directory bits. Every local payload in that column is read in
the same row, and every data word issues the same request vector. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1550
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open PulseSparse (Frame selected_iff opened_rep occupied domain)
open ExteriorTint.Local (Fiber)
open ExteriorFlow (Choice)
open ExteriorDual (Modes)
open ExteriorDual.Sparse (solitary)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {p k l K m : ℕ} {a : Fin (2^p)} {G : List (Fin (2^p))}
variable {cL : PulseSlot.Variable.Frame p 0 K k} {cR : PulseSlot.Variable.Frame p 0 K l}
    {v : Choice} {i : Fin m}

theorem ticket_fits (z : Fiber k l 1 v.2.1 v.1 a)
    (h : history cL cR v i z = some G) (s : Fiber.Payload z) :
    Fits m (Fiber.restore z s).1 :=
  Classical.choose ((ticket_spec cL cR v i a _ G).mp
    ((ticket_constant cL cR v i z s (anchor z)).trans h))

def windowDesk (z : Fiber k l 1 v.2.1 v.1 a) (h : history cL cR v i z = some G)
    (s : Fiber.Payload z) : Frame p 1 m K :=
  desk cL cR v (archive (Fiber.restore z s) (ticket_fits z h s))

def localFrames (z : Fiber k l 1 v.2.1 v.1 a) (h : history cL cR v i z = some G)
    (f : Modes 1) : Frame p 1 m K :=
  windowDesk z h ((anchor z).1,solitary f)

theorem desk_const (z : Fiber k l 1 v.2.1 v.1 a) (h : history cL cR v i z = some G)
    (s u : Fiber.Payload z) : (windowDesk z h s).q = (windowDesk z h u).q := by
  let E := Fiber.restore z s
  let J := Fiber.restore z u
  exact Ask.masked_eq cL cR v.1 E.2.1 J.2.1 E.2.2 J.2.2 (request_constant K z s u)

theorem localFrames_at (z : Fiber k l 1 v.2.1 v.1 a) (h : history cL cR v i z = some G)
    (s : Fiber.Payload z) : windowDesk z h s = localFrames z h (s.2 0) := by
  let u : Fiber.Payload z := ((anchor z).1,solitary (s.2 0))
  refine frame_ext ?_ (desk_const z h s u)
  exact congrArg (fun x => payloads x v.2.1)
    ((restore_edit z (anchor z) s).trans (restore_edit z (anchor z) u).symm)

theorem localFrames_focus (z : Fiber k l 1 v.2.1 v.1 a)
    (h : history cL cR v i z = some G) :
    Focus (windowDesk z h (anchor z)) i (localFrames z h) := by
  let B := windowDesk z h (anchor z)
  let E := Fiber.restore z (anchor z)
  obtain ⟨_,ha,_⟩ := (ticket_spec cL cR v i a E G).mp h
  obtain ⟨hs,hk⟩ := (address_spec B i a).mp ha
  obtain ⟨hb,b,hb',he⟩ := (selected_iff B i).mp hs
  have hr : a ∈ occupied B.q := PulseSparse.key_inj (he.symm.trans hk) ▸ hb'
  have hc : (domain B.x B.q).card ≤ m := Nat.le_of_not_gt (of_decide_eq_false hb)
  obtain ⟨j,_,hkey,hJ⟩ := focus_live (ticket_fits z h (anchor z)) v.2.1 a B.q hr hc
  have hji : j = i := (opened_rep B).unique j i a hkey hk
  subst j
  intro f
  let u : Fiber.Payload z := ((anchor z).1,solitary f)
  have heq : localFrames z h f = make (fun _ => B.q) v.2.1 (edit E.1 v.2.1 a f)
      (fits_edit (ticket_fits z h (anchor z)) v.2.1 a B.q hr hc f) := by
    refine frame_ext ?_ (desk_const z h u (anchor z))
    exact congrArg (fun x => payloads x v.2.1) (restore_edit z (anchor z) u)
  rw [heq]
  exact hJ f

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Invoice
section

/-! Squared error of the actual prepared row circuit on all active
local columns. The same bound pays for both directions, with no
factor for the number of possible directory keys. -/
set_option autoImplicit false
set_option maxHeartbeats 241000
set_option maxRecDepth 6550
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 1650
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open Model
open ExteriorHaar (W route routing rawGroups standardHamilton)
open ExteriorTint.Local (Fiber route_norm)
open ExteriorFlow (phase Choice install install_data)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {p k l K m L t w b : ℕ} {a : Fin (2^p)} {M ε : ℝ}
variable (cL : PulseSlot.Variable.Frame p 0 K k) (cR : PulseSlot.Variable.Frame p 0 K l)
    (v : Choice) (i : Fin m) (d : Bool) (y : ℝ) (U : Circuit (w+1))
    (hN : nativeWidth t (b*b) b ≤ w+1) (hb : 1+1 ≤ b)
    (X : Fin m → Bits (headBits t (b*b)+w))

def expense (x : W k l (2^p) 1) (z : Fiber k l 1 v.2.1 v.1 a) : ℝ :=
  if h : ∃ G, history cL cR v i z = some G then
    let G := Classical.choose h
    let Y := rawGroups k l 1 d v G y x
    let Z := phase (standardHamilton k l 1 d v.1 v.2.1 a) (-y) Y
    let S := resident (j:=Fiber.size z) (localFrames z (Classical.choose_spec h)) i X hN hb y
    let C := advance K p i hN hb (v.1 && d) U
    let A := S (Fiber.read z Y)
    let B := S (Fiber.read z Z)
    max (‖run C A - B‖^2) (‖run (dagger C) B - A‖^2)
  else 0

variable {hg : ∃ s : ℕ, 2^p = 2^s} {x : W k l (2^p) 1}

theorem expense_bound (hu : SwapAction U t (b*b) b ε) (hy : |y| ≤ 1)
    (hL : 0 < L) (hM : 0 ≤ M) (hMb : M ≤ b)
    (hP : (install k l 1 hg d v).bad (install_data v d) L b M x = 0)
    (z : Fiber k l 1 v.2.1 v.1 a) :
    let R := route k l (routing 1 hg d v) x
    expense cL cR v i d y U hN hb X R z ≤
      tariff t (b*b) b ε ^ 2 * score cL cR v i d y R z := by
  intro R
  rw [expense]
  split
  · rename_i h
    have ht := Classical.choose_spec h
    have he := (localFrames_focus z ht).advance_prefix X hu hN hb hy hL hM hMb
      (Fiber.clause z) z.1.val hP (Classical.choose h)
    rw [score_some cL cR v i d y R z ht,← mul_pow]
    exact max_le (pow_le_pow_left₀ (norm_nonneg _) he.2.1 2)
      (pow_le_pow_left₀ (norm_nonneg _) he.2.2 2)
  · rename_i h
    have hh : history cL cR v i z = none := by
      cases he : history cL cR v i z with
      | none => rfl
      | some G => exact (h ⟨G,he⟩).elim
    rw [score_none cL cR v i d y R z hh,mul_zero]

theorem expense_total (hu : SwapAction U t (b*b) b ε) (hy : |y| ≤ 1)
    (hL : 0 < L) (hM : 0 ≤ M) (hMb : M ≤ b) (hx : Supported m x)
    (hP : (install k l 1 hg d v).bad (install_data v d) L b M x = 0) :
    let R := route k l (routing 1 hg d v) x
    (∑ a : Fin (2^p), ∑ z : Fiber k l 1 v.2.1 v.1 a, expense cL cR v i d y U hN hb X R z) ≤
      (tariff t (b*b) b ε * ‖x‖)^2 := by
  intro R
  have hm := score_total cL cR v i d y R (hx.route (routing 1 hg d v))
  have hR : ‖R‖ = ‖x‖ := route_norm _ _
  rw [mul_pow,← hR]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun z _ =>
    expense_bound cL cR v i d y U hN hb X hu hy hL hM hMb hP z

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Tags
section

/-! The inactive word bits and two sparse archives at a distinguished
payload distinguish every active column. These tags use the same
register sizes for every possible pair of occupied lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 1550
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open Model
open NandCompiler (join zeros)
open BitCircuit (width code Encoding)
open ExteriorTint.Local (Fiber)
open ExteriorFlow (Choice)
open PulseSlot.Variable (Frame Pair paired paired_inj)
open ExteriorDual
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {p k l K m : ℕ}

abbrev Column (p k l : ℕ) (v : Choice) :=
  Σ a : Fin (2^p), Fiber k l 1 v.2.1 v.1 a

variable (cL : Frame p 0 K k) (cR : Frame p 0 K l) (v : Choice) (i : Fin m)

abbrev Live :=
  {z : Column p k l v // ∃ G, history cL cR v i z.2 = some G}

def center (z : Live cL cR v i) : Label p m k l :=
  archive (Fiber.restore z.val.2 (anchor z.val.2))
    (ticket_fits z.val.2 (Classical.choose_spec z.property) _)

theorem center_address (z : Live cL cR v i) :
    address (desk cL cR v (center cL cR v i z)) i = some z.val.1 := by
  obtain ⟨_,ha,_⟩ := (ticket_spec cL cR v i z.val.1
    (Fiber.restore z.val.2 (anchor z.val.2)) _).mp (Classical.choose_spec z.property)
  exact ha

theorem center_injective : Function.Injective (center cL cR v i) := by
  rintro ⟨⟨a,z⟩,hz⟩ ⟨⟨b,u⟩,hu⟩ h
  have he : some a = some b :=
    (center_address cL cR v i ⟨⟨a,z⟩,hz⟩).symm.trans
      ((congrArg (fun y => address (desk cL cR v y) i) h).trans
        (center_address cL cR v i ⟨⟨b,u⟩,hu⟩))
  have hab : a = b := Option.some.inj he
  subst b
  have hc : Fiber.restore z (anchor z) = Fiber.restore u (anchor u) :=
    congrArg (fun E : Label p m k l => (E.1.val,E.2)) h
  have hzu := Fiber.restore_inj hc
  subst u
  rfl

abbrev witnessWidth (K p m : ℕ) :=
  (Sparse.span m K p 0 + Sparse.span m K p 0) + width (Pair p 0 K)

def witnessWord (z : Live cL cR v i) : Bits (witnessWidth K p m) :=
  let E := center cL cR v i z
  join (both (K:=K) (fun _ _ => none) (fun _ _ => zeros 0) E.1) (code (paired cL cR E.2))

theorem witness_injective : Function.Injective (witnessWord cL cR v i) := by
  intro z u h
  apply center_injective cL cR v i
  apply Prod.ext
  · exact both_inj (K:=K) (fun _ _ => none) (fun _ _ => zeros 0) (join_left_eq h)
  exact paired_inj cL cR (Encoding.inj (join_right_eq h))

end FourierSchur.ExteriorJoin.Indexed

end
end
