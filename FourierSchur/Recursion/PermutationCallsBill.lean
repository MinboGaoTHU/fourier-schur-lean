import FourierSchur.Recursion.PermutationCallsCall
import FourierSchur.Recursion.RecursiveTransformIntervals

-- Permutation Calls Bill
section

/-! Exact ordered tickets for the terminal circuits. Ordinary costs
exclude the literal lengths of the placed calls. Width is charged once
on the shared register. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls
open Model QueryPhysical
open InteractionLayerNext (Printed Installed chain chain_printed)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ state pairBits)
open RowHalvingScale (Input base calls undo)
open PermutationNetwork (job)
open RecursiveCompiler (Maps permuted amount)
open RecursiveCompiler.Direct (inverseEnd Enc)
open RowRecursionPrice (tolerance retained delta boundary)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open RowEncoding (Lock label)
variable {L M r v t K e A i : ℕ} {T V E F U : Machine} {lib : Library} {B η ζ ε : ℝ}

open InteractionLayerNext.Rows (directed execute pack)
open RecursiveCompiler (Cell leave)
open RowHalvingPrint (rowToken finishCode)

def Has (T : Machine) (c : Cell) (xs : List ℕ) :=
  ∃ g, Billed (Extended (Lock T)) c.2 g xs

def Budget (T : Machine) (c : Cell) (xs : List ℕ) (a : ℕ) :=
  ∃ g, Billed (Extended (Lock T)) c.2 g xs ∧ g+6*c.1 ≤ a

variable {u w p : Cell} {x y : List ℕ} {b c f : ℕ}

theorem Has.gates (u : Cell) : Has T u [] := ⟨_,.gates u.2⟩

theorem Has.seq (h : Has T u x) (g : Has T w y) : Has T (chain u w) (x++y) := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,d⟩ := g
  exact ⟨_,chain_paid (u:=u) (v:=w) a d⟩

theorem Has.carry (h : Has T u x) (n : ℕ) : Has T (leave n u) x := by
  obtain ⟨k,a⟩ := h
  exact ⟨k,a.place (GridFlagAux.turn (Control.flat n u.1))⟩

theorem Has.rev (h : Has T u x) : Has T (directed u true) x.reverse := by
  obtain ⟨k,a⟩ := h
  exact ⟨k,a.dagger⟩

theorem Budget.has (h : Budget T u x b) : Has T u x := by
  obtain ⟨k,a,_⟩ := h
  exact ⟨k,a⟩

theorem Budget.gates (u : Cell) : Budget T u [] (amount u) :=
  ⟨_,.gates u.2,le_rfl⟩

theorem Budget.weaken (h : Budget T u x b) (hc : b ≤ c) : Budget T u x c := by
  obtain ⟨k,a,w⟩ := h
  exact ⟨k,a,w.trans hc⟩

theorem Budget.seq (h : Budget T u x b) (g : Budget T w y c) :
    Budget T (chain u w) (x++y) (b+c) := by
  obtain ⟨k,a,hk⟩ := h
  obtain ⟨j,d,hj⟩ := g
  refine ⟨k+j,chain_paid (u:=u) (v:=w) a d,?_⟩
  rw [InteractionLayerNext.chain_width]
  omega

theorem Budget.rev (h : Budget T u x b) : Budget T (directed u true) x.reverse b := by
  obtain ⟨k,a,hk⟩ := h
  exact ⟨k,a.dagger,hk⟩

theorem Budget.refund (h : Budget T u x b) (g : Budget T w y c)
    (hp : Has T p (x++y)) (hl : amount p ≤ amount u + amount w + f) :
    Budget T p (x++y) (b+c+f) := by
  obtain ⟨k,a,hk⟩ := h
  obtain ⟨j,d,hj⟩ := g
  obtain ⟨s,l⟩ := hp
  refine ⟨s,l,?_⟩
  rw [amount,amount,amount,RowEncoding.locked_length a,RowEncoding.locked_length d,
    RowEncoding.locked_length l,List.map_append,List.sum_append] at hl
  omega

def terminalLabel (L M r v A j : ℕ) :=
  label L (rowToken L r (base L r) v (finishCode L M r v j),A)

def jobRows (L M r v : ℕ) := pack (L^2) L M r (base L r) v

theorem box (T : Machine) (a b : ℕ) (s : Bool) (h : b.unpair.1 = a) :
    Budget T (directed (T a) s) [b] (6*(T a).1) := by
  have u := Lock.print (T:=T) b
  rw [h] at u
  refine ⟨0,?_,by simp [directed]⟩
  cases s
  · exact .call (.seed u)
  · exact .call (.inverse (.seed u))

theorem fixed (T : Machine) (L M r v A i : ℕ) (hi : i < 4) :
    let c := execute T i (jobRows L M r v)
    Budget T c [terminalLabel L M r v A (3-i)] (6*c.1) := by
  intro z
  apply box
  rw [terminalLabel,(RowEncoding.tag_read ..).2,jobRows,InteractionLayerNext.Rows.index_eq]
  interval_cases i <;> rfl

end FourierSchur.PermutationCalls

end
end

-- Permutation Calls Draw
section

/-! Flatten a batch onto its exact physical register. A zero-gate
instruction declares the common width, also in the empty case. -/
set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Line
open Model Control SmallUniform
open MainSpacePrint (Draws cells nested)
open TransformReduction (Machine Box)
open RowCircuitGenerator (Address block)
variable {P U : Machine} {l r : List Address} {n : ℕ} {v : Box} {q i : ℕ}

theorem next {c : Circuit n} (hw : v.1 ≤ n) (hl : Draws P l ⟨n,c⟩)
    (hr : Draws P r v) : Draws P (l++r) ⟨n,c ++ widen hw v.2⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact hl.fits a h
    · exact (hr.fits a h).trans hw
  · obtain ⟨a,ha,ea⟩ := hl.full
    exact ⟨a,List.mem_append_left _ ha,ea⟩
  · change (c ++ widen hw v.2).length = _
    rw [List.length_append,widen_length,hr.length,List.map_append,List.sum_append]
    exact congrArg (· + _) hl.length
  · intro N b t e h ho
    have h₁ := hl.run_eq t e h ho
    have h₂ := hr.run_eq t (nest e (widenLayout hw))
      ((Nat.add_le_add_left hw t).trans h) (fun i => ho (widenLayout hw (.inl i)))
    rw [← nested] at h₂
    have e₁ : cells P N t (l++r) = cells P N t l ++ cells P N t r := by
      simp only [cells,RowCircuitGenerator.block,List.map_append,List.flatMap_append]
    have e₂ : place e (c ++ widen hw v.2) = place e c ++ place e (widen hw v.2) :=
      List.map_append
    change run (cells P N t (l++r)) = run (place e (c ++ widen hw v.2))
    apply LinearIsometryEquiv.ext
    intro x
    rw [e₁,e₂,run_append,run_append,h₁,h₂]
    rfl

theorem series {k : ℕ → ℕ} {ls : ℕ → List Address}
    (hl : Draws P l ⟨room k U q,[]⟩)
    (hr : ∀ i < k q, Draws P (ls i) (U (Nat.pair q i))) :
    Draws P (l ++ (List.range (k q)).flatMap ls) (build k U q) := by
  have h (i : ℕ) (hi : i ≤ k q) :
      Draws P (l ++ (List.range i).flatMap ls)
        ⟨room k U q,(List.range i).flatMap (row k U q)⟩ := by
    induction i with
    | zero => simpa using hl
    | succ i ih =>
      have d : Draws P (ls i) (U (select k q i)) := by
        rw [at_index (show i < k q from hi)]
        exact hr i hi
      rw [List.range_succ]
      simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        ← List.append_assoc]
      exact next (fits k U q i) (ih (Nat.le_of_succ_le hi)) d
  exact h _ le_rfl

end FourierSchur.PermutationCalls.Line

end
end

-- Permutation Calls Machine
section

/-! Combine the large-letter initializer, the ordered halving loop and
the inverse extension. The same list is used for all promised vectors. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls
open Model QueryPhysical
open InteractionLayerNext (Printed Installed chain chain_printed)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ state pairBits)
open RowHalvingScale (Input base calls undo)
open PermutationNetwork (job)
open RecursiveCompiler (Maps permuted amount)
open RecursiveCompiler.Direct (inverseEnd Enc)
open RowRecursionPrice (tolerance retained delta boundary)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open RowEncoding (Lock label)
variable {L M r v t K e A i : ℕ} {T V E F U : Machine} {lib : Library} {B η ζ ε : ℝ}

theorem accumulated (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hB : 0 ≤ B) (hb : 16*(factor A B+1) ≤ (L:ℝ))
    (hε : ε ≤ Real.exp (-(A:ℝ)*L)/2) (hη : η+ζ ≤ 2*tolerance A L) :
    ε + (loss L M r A + (6*tolerance A L + (η+ζ))) ≤ Real.exp (-(A:ℝ)*L) := by
  obtain ⟨_,_,hj,hw,_⟩ := PermutationNetwork.schedule h ha hB hb
  have hf : 0 ≤ factor A B := by unfold factor; positivity
  have hL : 0 ≤ (L:ℝ) := by positivity
  have hk : (explicitJ L M r A:ℝ) ≤ factor A B*L :=
    le_trans (Nat.cast_le.mpr hj) (by linarith only [hw])
  have he : 6*(explicitJ L M r A:ℝ)+16 ≤ Real.exp L := by
    linarith only [hk,hb,hf,Real.quadratic_le_exp_of_nonneg hL,
      mul_le_mul_of_nonneg_right hb hL,Nat.cast_nonneg (α:=ℝ) (explicitJ L M r A)]
  have hid : Real.exp (-(A:ℝ)*L) = Real.exp L * tolerance A L := by
    rw [tolerance,← Real.exp_add]
    congr 1
    ring
  have ht : 0 ≤ tolerance A L := (Real.exp_pos _).le
  unfold loss
  linarith only [mul_le_mul_of_nonneg_right he ht,hid,hε,hη]

def Prepared (u : Line.UnitGate) (h : Input L M r v) (A : ℕ) (ε : ℝ) : Prop :=
  let J := explicitJ L M r A
  let hr : r ≤ size (base L r) J := (Nat.le_add_right _ _).trans (RowHalving.base_le ..)
  let hd := (RowHalvingScale.data h).2.2.1.trans hr
  ∀ y : Domain M r v, Maps u (InitWires.src y.val) (state hd hr 1 y) ε

def Children (p q : Line.UnitGate) (h : Input L M r v) (η ζ : ℝ) : Prop :=
  let d := 2*delta L r
  let c := highRows L r
  let w := RowRecursionPrice.width M r v
  let hd : 1 ≤ d := by have := (RowHalvingScale.data h).2.2.2.2.2.1; unfold d; omega
  let hc : 1 ≤ c := by unfold c highRows; unfold d at hd; omega
  Enc p (RowRecursionChild.cap M c w) c w hc η ∧
  Enc q (boundary L M r v) d w hd ζ

theorem action (ht : Printed T) (hT : Ordered V T t K e) (hn : K ≤ L^2)
    (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hB : 0 ≤ B) (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : regular V lib t L M r v A)
    (hp : 0 < (A:ℝ)) (hL : 840+5*B+((A:ℝ)+1) ≤ (L:ℝ))
    (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hε : ε ≤ Real.exp (-(A:ℝ)*L)/2) (hc : η+ζ ≤ 2*tolerance A L)
    (i : ℕ) (U E F : Machine) :
    let z := job L M r v A i
    Prepared (U z) h A ε → Children (E z) (F z) h η ζ →
    ∀ y : Domain M r v, Maps (machine U T E F z) (InitWires.src y.val)
      (permuted (RowHalvingScale.data h).2.2.1 y) (Real.exp (-(A:ℝ)*L)) := by
  intro z hu ch y
  have h₁ := (loop_action hT hn h ha hB hb hs i).2.2 y
  have h₂ := terminal ht hT hn h ha hB hb hs hp hL hη hζ E F i ch.1 ch.2 y
  exact ((hu y).seq (h₁.seq h₂)).weaken (accumulated h ha hB hb hε hc)

end FourierSchur.PermutationCalls

end
end

-- Permutation Calls Terminal Bill
section

/-! Charge all four ordered changes, the two child encoders and the
ordinary terminal wiring. A dagger reverses the complete ticket list. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls
open Model QueryPhysical
open InteractionLayerNext (Printed Installed chain chain_printed)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ state pairBits)
open RowHalvingScale (Input base calls undo)
open PermutationNetwork (job)
open RecursiveCompiler (Maps permuted amount)
open RecursiveCompiler.Direct (inverseEnd Enc)
open RowRecursionPrice (tolerance retained delta boundary)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open RowEncoding (Lock label)
variable {L M r v t K e A i : ℕ} {T V E F U : Machine} {lib : Library} {B η ζ ε : ℝ}

open RecursiveCompiler
open InteractionLayerNext.Rows (execute directed)
variable {b c : ℕ} {x y : List ℕ} {p q : Cell}

theorem bill_pass {d N : ℕ} (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (hv : N ≤ M)
    (ha : Budget T p x b) (hz : Budget T q y c) :
    Budget T (pass hm hn N p q) (x++y) (b+c+AppendRoute.fee M) := by
  apply ha.refund hz
  · have u := (ha.has.carry (RowExtensionPrinter.Stage.pairSize M)).seq
      ((Has.gates (separator hm hn)).seq ((hz.has.carry (RowExtensionPrinter.Stage.header M)).seq
        (Has.gates (cutter hm d N))))
    simp only [List.nil_append,List.append_nil] at u
    exact u
  · have u := pass_bill hm hn hv p q
    unfold amount
    omega

theorem bill_suffix {d : ℕ} (hm : 1 ≤ M) (hs : r+d ≤ 2*M)
    (ha : Budget T p x b) (hz : Budget T q y c) :
    Budget T (Tail.suffix hm hs p q) (x++y) (b+c+AppendRoute.fee M) := by
  apply ha.refund hz
  · exact (ha.has.carry _).seq ((Has.gates _).seq ((Has.gates _).seq hz.has))
  · have u := Tail.cost hm hs p q
    unfold amount
    omega

theorem bill_steps {d n a : ℕ} (hm : 1 ≤ M) (hn : 1 ≤ RowRecursionChild.cap M n a)
    (hd : 1 ≤ d*a) (he : Has T p x) (hf : Has T q y) :
    Has T (Direct.steps hm d n a hn hd p q) (x.reverse++y) := by
  exact (Has.gates _).seq ((he.rev.carry _).seq
    ((Has.gates _).seq ((Has.gates _).seq (hf.carry _))))

theorem bill_middle (h : Input L M r v) (i : ℕ)
    (he : Budget T (E (job L M r v A i)) x b)
    (hf : Budget T (F (job L M r v A i)) y c) :
    Budget T (Direct.middle E F (job L M r v A i)) (x.reverse++y) (b+c+AppendRoute.fee M) := by
  apply he.rev.refund hf
  · rw [Direct.middle_eq h]
    exact bill_steps _ _ _ he.has hf.has
  · rw [reverse_amount]
    exact Direct.cost h E F A i

def tailKeys (L M r v A : ℕ) (x y : List ℕ) :=
  let f := terminalLabel L M r v A
  [f 0,f 1] ++ ((x.reverse++y) ++ [f 2,f 3])

def gap (M r : ℕ) :=
  81+15*(RowExtensionPrinter.Stage.pairSize M+pairBits M r)

def boxFee (L M r v : ℕ) (T : Machine) (j : ℕ) :=
  6*(execute T j (jobRows L M r v)).1

theorem bill_begin (T : Machine) (h : Input L M r v) (A i : ℕ) :
    let f := terminalLabel L M r v A
    Budget T (Tail.beginInverse T (job L M r v A i)) [f 0,f 1]
      (boxFee L M r v T 2 + boxFee L M r v T 3 + AppendRoute.fee M) := by
  intro f
  rw [Tail.beginInverse,request_eq,Tail.exact_job (RowHalvingScale.extension h)]
  exact (bill_suffix _ _ (fixed T L M r v A 2 (by decide))
    (fixed T L M r v A 3 (by decide))).rev

theorem bill_finish (T : Machine) (h : Input L M r v) (A i : ℕ) :
    let f := terminalLabel L M r v A
    Budget T (RecursiveCompiler.recover T (job L M r v A i)) [f 2,f 3]
      (boxFee L M r v T 0 + boxFee L M r v T 1 + AppendRoute.fee M + gap M r) := by
  intro f
  rw [recover_eq,terminalPass,request_eq,pack_pass (RowHalvingScale.extension h)]
  have hy : amount (Erase.gate (RowExtensionPrinter.Stage.pairSize M)
      (pairBits M (retained L r+2*delta L r))) ≤ gap M r := by
    rw [(RowHalvingScale.cut h).1]
    exact Erase.fee _ _
  exact (bill_pass _ _ (RowRecursionPrice.boundary_ok (RowHalvingScale.extension h)).2.2
    (fixed T L M r v A 0 (by decide)) (fixed T L M r v A 1 (by decide))).rev.seq
      ((Budget.gates _).weaken hy)

theorem tail_bill (h : Input L M r v) (i : ℕ)
    (he : Budget T (E (job L M r v A i)) x b)
    (hf : Budget T (F (job L M r v A i)) y c) :
    let W := boxFee L M r v T
    Budget T (inverseEnd T E F (job L M r v A i)) (tailKeys L M r v A x y)
      (b+c+3*AppendRoute.fee M+gap M r+(W 0+W 1+W 2+W 3)) := by
  intro W
  exact ((bill_begin T h A i).seq
    ((bill_middle h i he hf).seq (bill_finish T h A i))).weaken (by unfold W; omega)

end FourierSchur.PermutationCalls

end
end

-- Permutation Calls Ledger
section

/-! Complete receipt for V. Both child bills stay interleaved between
the first and second pairs of terminal changes. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls
open Model QueryPhysical
open InteractionLayerNext (Printed Installed chain chain_printed)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ state pairBits)
open RowHalvingScale (Input base calls undo)
open PermutationNetwork (job)
open RecursiveCompiler (Maps permuted amount)
open RecursiveCompiler.Direct (inverseEnd Enc)
open RowRecursionPrice (tolerance retained delta boundary)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open RowEncoding (Lock label)
variable {L M r v t K e A i : ℕ} {T V E F U : Machine} {lib : Library} {B η ζ ε : ℝ}

open RowHalvingPrint (callCode requestAt)
variable {b c : ℕ} {x y : List ℕ}

theorem four_bound (ht : Printed T) (hT : Ordered V T t K e) (hn : K ≤ L^2)
    (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hB : 0 ≤ B) (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : regular V lib t L M r v A)
    (hp : 0 < (A:ℝ)) :
    let W := boxFee L M r v T
    W 0 + W 1 + W 2 + W 3 ≤ 24*(M*(L^2)^e) := by
  obtain ⟨hm,hw,G,R,ε,hg,hi⟩ := closing h ha hB hb hs
  have hA : ((A:ℝ)+1)*L ≤ ((L^2:ℕ):ℝ) := by
    rw [Nat.cast_pow,pow_two]
    unfold factor at hb
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨_,_,_,_,_,_,p⟩ :=
    MainPhysical.Ports.audit ht hT hn (RowHalvingScale.extension h) hp hA hm hw hg hi
  simp only [List.map_cons,List.map_nil] at p
  unfold RowRecursionPrice.changes at p
  obtain ⟨a,d,g,f⟩ := RecursiveCompiler.Calls.four p
  intro W
  have h₀ := a.1.1
  have h₁ := d.1.1
  have h₂ := g.1.1
  have h₃ := f.1.1
  unfold W boxFee jobRows
  omega

def after (L M r v A : ℕ) (x y : List ℕ) :=
  transcript L M r v A ++ tailKeys L M r v A x y

def overhead (L M r A e : ℕ) :=
  charge L M r A + 6*width L M r A e + 3*AppendRoute.fee M + gap M r + 24*(M*(L^2)^e)

theorem ledger (ht : Printed T) (hT : Ordered V T t K e) (hn : K ≤ L^2)
    (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hB : 0 ≤ B) (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : regular V lib t L M r v A)
    (hp : 0 < (A:ℝ)) (i : ℕ) (U E F : Machine) :
    let z := job L M r v A i
    Budget T (E z) x b → Budget T (F z) y c →
    Budget T (machine U T E F z) (after L M r v A x y)
      (amount (U z) + b + c + overhead L M r A e) := by
  intro z he hf
  obtain ⟨hw,⟨g,hg,hg'⟩,_⟩ := loop_action hT hn h ha hB hb hs i
  have p : Budget T (loop T z) (transcript L M r v A)
      (charge L M r A + 6*width L M r A e) :=
    ⟨g,hg',Nat.add_le_add hg (Nat.mul_le_mul_left 6 hw)⟩
  have t := tail_bill h i (E:=E) (F:=F) he hf
  have hw' := four_bound ht hT hn h ha hB hb hs hp
  refine ((Budget.gates (U z)).seq (p.seq t)).weaken ?_
  unfold overhead
  omega

def codes (L M r v A : ℕ) :=
  (callCode L M r v (explicitJ L M r A)).map (fun p => label L (p,A))

theorem codes_eq (L M r v A : ℕ) :
    let f := terminalLabel L M r v A
    codes L M r v A = transcript L M r v A ++ [f 0,f 1,f 2,f 3] := by
  intro f
  let J := explicitJ L M r A
  let g := fun i => label L (requestAt L M r v J i,A)
  have last (n : ℕ) : g (2*J+n) = f n := by
    unfold g f
    rw [requestAt,if_neg (by omega),show 2*J+n-2*J=n by omega]
    rfl
  rw [codes,callCode,List.map_map]
  change (List.range (2*J+4)).map g = (List.range (2*J)).map g ++ _
  rw [List.range_succ,List.range_succ,List.range_succ,List.range_succ]
  simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,
    List.nil_append,last 1,last 2,last 3]
  rw [show g (2*J) = f 0 from last 0]

theorem inserted (L M r v A : ℕ) (x y : List ℕ) :
    let cs := codes L M r v A
    after L M r v A x y =
      cs.take (cs.length-2) ++ x.reverse ++ y ++ cs.drop (cs.length-2) := by
  dsimp only
  rw [codes_eq]
  let f := terminalLabel L M r v A
  let a := transcript L M r v A ++ [f 0,f 1]
  have e : transcript L M r v A ++ [f 0,f 1,f 2,f 3] = a ++ [f 2,f 3] := by
    unfold a
    rw [List.append_assoc]
    rfl
  rw [e,show (a ++ [f 2,f 3]).length-2 = a.length by simp,List.take_left,List.drop_left]
  simp only [after,tailKeys,a,f,List.append_assoc]

end FourierSchur.PermutationCalls

end
end
