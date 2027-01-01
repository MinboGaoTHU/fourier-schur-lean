import FourierSchur.Workspace.PrintDraw
import FourierSchur.CollectiveSwaps.Paths
import FourierSchur.RowOperations.RowCircuitGeneratorInput
import FourierSchur.AlphabetCircuits.GridRequestTM

-- Recursive Transform Intervals
section

/-! Match every chronological occurrence to a single interval in the
physical Fourier transform, with exactly one ordinary circuit in each
gap. This decomposition does not deduplicate repeated keys. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform
open MainSwap.Direct (Piece Route Outline)
open TransformReduction (Machine data widths)
open RowEncoding (Lock)
open RowCircuitGenerator (Address gates)
open Model QueryPhysical
open FourierSchur.Uniform (Instance)
variable {T : Machine} {n g K : ℕ} {U : Circuit n} {x : Instance}

structure Interval (T : Machine) (n : ℕ) where
  before : Circuit n
  code : Address
  route : Route (widths T code.1) n

namespace Interval

def rendered (z : Interval T n) := z.before ++ z.route.apply (gates (data T) z.code)

def ordinary (z : Interval T n) := z.before.length

def times (zs : List (Interval T n)) (v : Circuit n) :=
  (zs.map ordinary).sum + v.length

def fold (zs : List (Interval T n)) (v : Circuit n) :=
  zs.flatMap rendered ++ v

def realizes (zs : List (Interval T n)) (v : Circuit n)
    (c : Circuit n) (k : ℕ) (xs : List Address) :=
  fold zs v = c ∧ times zs v = k ∧ zs.map code = xs

theorem prepend {v c : Circuit n} {k : ℕ} {xs : List Address}
    {zs : List (Interval T n)} (h : realizes zs v c k xs) (u : Circuit n) :
    ∃ (ps : List (Interval T n)) (w : Circuit n),
      realizes ps w (u ++ c) (u.length + k) xs := by
  obtain ⟨rfl,rfl,rfl⟩ := h
  cases zs with
  | nil => exact ⟨[],u++v,by simp [realizes,fold,times]⟩
  | cons z zs =>
    refine ⟨{z with before := u ++ z.before}::zs,v,?_⟩
    simp [realizes,fold,times,rendered,ordinary,List.append_assoc,Nat.add_assoc]

theorem carrier {k b : ℕ} {u : Circuit k}
    (hc : Lock T k b u) (r : Route k n) (a : Address) (ha : a.1 = b.unpair.1) :
    ∃ p : Route (widths T a.1) n,
      p.apply (gates (data T) a) = r.apply u := by
  have e : ∃ p : Route (widths T a.1) n, p.apply (data T a.1) = r.apply u := by
    cases hc
    unfold widths data
    rw [ha]
    exact ⟨r,rfl⟩
  obtain ⟨p,hp⟩ := e
  rw [← hp,gates]
  split
  · refine ⟨(Route.inverse Route.start).compose p,?_⟩
    rw [Route.apply_compose,Route.apply,Route.apply,TMAdjoint.involutive]
  · exact ⟨p,rfl⟩

theorem gaps {xs : List Address} (ps : List (Piece n))
    (hv : ∀ q ∈ ps, q.valid (Lock T))
    (hk : xs.map (fun a => a.2.2) = ps.flatMap Piece.key)
    (hs : ∀ a ∈ xs, a.2.2.unpair.1 = a.1) :
    ∃ (zs : List (Interval T n)) (v : Circuit n),
      realizes zs v (ps.flatMap Piece.gates) (ps.map Piece.cost).sum xs := by
  induction ps generalizing xs with
  | nil =>
    have hz := List.map_eq_nil_iff.mp hk
    subst xs
    exact ⟨[],[],by simp [realizes,fold,times]⟩
  | cons p ps ih =>
    have hv' : ∀ w ∈ ps, w.valid (Lock T) := fun w hw => hv w (List.mem_cons_of_mem _ hw)
    have h := hv p List.mem_cons_self
    rw [List.flatMap_cons] at hk
    rw [List.flatMap_cons,List.map_cons,List.sum_cons]
    cases p with
    | plain c =>
      obtain ⟨zs,v,hr⟩ := ih (xs:=xs) hv' hk hs
      exact prepend hr c
    | copy b c r =>
      cases xs with
      | nil => simp [Piece.key] at hk
      | cons a xs =>
        simp only [List.map_cons,Piece.key,List.cons_append,List.nil_append,List.cons.injEq] at hk
        obtain ⟨zs,v,hr,ht,he⟩ := ih (xs:=xs) hv' hk.2
          (fun y hy => hs y (List.mem_cons_of_mem _ hy))
        obtain ⟨p,hp⟩ := carrier (show Lock T _ b c from h) r a
          ((hs _ List.mem_cons_self).symm.trans (congrArg (fun j : ℕ => j.unpair.1) hk.1))
        refine ⟨⟨[],a,p⟩::zs,v,?_,?_,?_⟩
        · rw [fold,List.flatMap_cons,List.append_assoc]
          simp only [rendered,List.nil_append,hp,Piece.gates]
          exact congrArg (List.append _) hr
        · simpa only [times,List.map_cons,List.sum_cons,ordinary,List.length_nil,zero_add,
            Piece.cost] using ht
        · rw [List.map_cons,he]

theorem align (b : Bool) (h : Billed (Extended (Lock T)) U g (RowEncoding.names K x b)) :
    ∃ (zs : List (Interval T n)) (v : Circuit n),
      realizes zs v U g (schedule K x b) := by
  obtain ⟨ps,hu,hg,hk,hv⟩ := MainSwap.Direct.trace h
  rw [hu,hg]
  exact gaps ps hv ((labels K x b).trans hk) (synchronized K x b)

end Interval
end FourierSchur.RecursiveTransform

end
end

-- Recursive Transform Choice
section

/-! A selector whose two alternatives can have different output widths
and arbitrarily different gate counts. The inactive branch is always
queried at the fixed dummy index 0, so its cost is constant. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime TMList
open SmallEraseTM (parameters)
open TransformReduction (Machine data widths)
open InteractionLayerNext (Printed)
open Polynomial (X eval_X eval_add eval_C)

def select (U T : Machine) (f : ℕ → Bool) : Machine :=
  fun j => if f j then U j else T j

def amountAt (u : TransformReduction.Box) := u.2.length

def report (u : TransformReduction.Box) (p : ℕ) (s : Tape) :=
  ∃ ts : List Tape, List.Forall₂ (Describes p) u.2 ts ∧ s = unsigned u.1 ++ ts.flatten

theorem selector {U T : Machine} (hu : Printed U) (ht : Printed T) {f : ℕ → Bool}
    (hf : Fast f) : Printed (select U T f) := by
  have hwidth : Fast (fun j => (select U T f j).1) := by
    simp only [select,apply_ite Sigma.fst]
    exact hf.branch hu.1 ht.1
  let a (i : ℕ) := if f i then i else 0
  let b (i : ℕ) := if f i then 0 else i
  let D := data (select U T f)
  let G := fun i => data U (a i)
  let H := fun i => data T (b i)
  have h₀ : Fast a := hf.branch fast_id (fast_const 0)
  have h₁ : Fast b := hf.branch (fast_const 0) fast_id
  have hG := SmallUniform.uniform_reindex hu.2.1 h₀
  have hH := SmallUniform.uniform_reindex ht.2.1 h₁
  obtain ⟨u,wu,su⟩ := (uniform_iff parameters G).mp hG
  obtain ⟨v,wv,sv⟩ := (uniform_iff parameters H).mp hH
  have wa : Writes (charge parameters D) (query parameters) u := by
    refine wu.reindex id (X+Polynomial.C (U 0).2.length) ?_
    intro q
    rw [eval_add,eval_X,eval_C]
    change amountAt (U (a q.1)) + q.2 + (parameters.encode q.1).length ≤
      amountAt (select U T f q.1) + q.2 + (parameters.encode q.1).length + amountAt (U 0)
    by_cases h : f q.1
    · simp only [a,select,if_pos h]; omega
    · simp only [a,select,if_neg h]; omega
  have wb : Writes (charge parameters D) (query parameters) v := by
    refine wv.reindex id (X+Polynomial.C (T 0).2.length) ?_
    intro q
    rw [eval_add,eval_X,eval_C]
    change amountAt (T (b q.1)) + q.2 + (parameters.encode q.1).length ≤
      amountAt (select U T f q.1) + q.2 + (parameters.encode q.1).length + amountAt (T 0)
    by_cases h : f q.1
    · simp only [b,select,if_pos h]; omega
    · simp only [b,select,if_neg h]; omega
  have ha := hf.apply (u:=Prod.fst) (SmallUniform.binary_k D)
  have hs := EffectiveLibraryInteger.tuple (f:=fun q : ℕ × ℕ => f q.1)
    (g:=fun q => (u q,v q)) ha (EffectiveLibraryInteger.tuple (f:=u) (g:=v) wa wb)
  have hj := fast_id (α:=Bool × Tape × Tape)
  have ho := (hj.fst.branch hj.snd.fst hj.snd.snd).apply
    (u:=fun q : ℕ × ℕ => (f q.1,u q,v q)) hs
  have hd : Uniform parameters (widths (select U T f)) D := by
    apply (uniform_iff parameters D).mpr
    refine ⟨fun q => if f q.1 then u q else v q,ho,?_⟩
    intro q
    have hsu := su q
    have hsv := sv q
    change report (U (a q.1)) q.2 (u q) at hsu
    change report (T (b q.1)) q.2 (v q) at hsv
    change report (select U T f q.1) q.2 (if f q.1 then u q else v q)
    by_cases h : f q.1
    · simpa only [select,a,if_pos h] using hsu
    · simpa only [select,b,if_neg h] using hsv
  exact ⟨hwidth,hd,TMAdjoint.uniform_dagger hd⟩

def fork (T : Machine) : Machine :=
  let U : Machine := fun j => ⟨SmallUniform.rawWidth j.unpair.2,SmallUniform.rawCapacity j.unpair.2⟩
  select U (fun j => T j.unpair.2) (fun j => decide (j.unpair.1 = 1))

theorem fork_printed {T : Machine} (ht : Printed T) : Printed (fork T) := by
  have hu := SmallUniform.uniform_reindex SmallUniform.rawCapacity_print TMPair.unpair.snd
  have hv := SmallUniform.uniform_reindex ht.2.1 TMPair.unpair.snd
  exact selector
    ⟨SmallUniform.rawWidth_fast.comp TMPair.unpair.snd,hu,TMAdjoint.uniform_dagger hu⟩
    ⟨ht.1.comp TMPair.unpair.snd,hv,TMAdjoint.uniform_dagger hv⟩
    (EffectiveLibraryBinary.nat_eq.comp (TMPair.unpair.fst.pair (fast_const 1)))

theorem fork_shift (T : Machine) (j : ℕ) : fork T (Nat.pair 0 j) = T j := by
  simp [fork,select]

theorem fork_terminal (T : Machine) (j : ℕ) :
    fork T (Nat.pair 1 j) = ⟨SmallUniform.rawWidth j,SmallUniform.rawCapacity j⟩ := by
  let F : ℕ → TransformReduction.Box := fun i => ⟨SmallUniform.rawWidth i,SmallUniform.rawCapacity i⟩
  change (if decide ((Nat.pair 1 j).unpair.1 = 1) then F (Nat.pair 1 j).unpair.2
    else T (Nat.pair 1 j).unpair.2) = F j
  rw [Nat.unpair_pair]
  rfl

end FourierSchur.RecursiveTransform

end
end

-- Main Space Print Route
section

/-! Print a routed machine call together with its intervening ordinary
gates. The direction on the address is independent of the direction
of the enclosing layout. The cost label is kept verbatim. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace FourierSchur.MainSpacePrint
open Model QueryPhysical EffectiveLibraryBits
open TransformReduction (Machine widths data)
open RowCircuitGenerator (Address gates)
open InteractionLayerNext (Printed)
open InteractionLayerNext.Rows (printed_signed)
open RecursiveTransform (Interval select selector)
open MainSwap.Direct (Route)
open RowEncoding (Lock)
open SmallEraseTM (parameters)
variable {T : Machine} {n : ℕ}

def intervalBox (r : Interval T n) : Σ k, Circuit k := ⟨n,r.rendered⟩

theorem interval_printed {N : ℕ → ℕ} (z : ∀ j, Interval T (N j))
    (ht : Printed T) (hp : Printed (fun j => ⟨N j,(z j).before⟩))
    (ha : Fast (fun j => (z j).code)) (f : ℕ → ℕ → ℕ)
    (hf : Fast (fun i : ℕ × ℕ => f i.1 i.2))
    (he : ∀ i j, ((z i).route.index j).val = f i j.val)
    (hc : Fast (fun j => (z j).route.mirroredBit))
    (hb : Fast (fun j => (z j).route.reverse)) :
    Printed (fun j => intervalBox (z j)) := by
  have h₁ := printed_signed ht ha.fst ha.snd.fst
  have h₂ := Route.print h₁ hp.1 (fun j => (z j).route) f hf he hc hb
  have hu : Generation.Uniform parameters N (fun j => (z j).rendered) :=
    TMAdjoint.uniform_append hp.2.1 h₂.2.1
  exact ⟨hp.1,hu,TMAdjoint.uniform_dagger hu⟩

theorem interval_billed (z : Interval T n) (hz : z.code.2.2.unpair.1 = z.code.1) :
    Billed (Extended (Lock T)) z.rendered z.ordinary [z.code.2.2] := by
  have h₀ : Lock T (widths T z.code.1) z.code.2.2 (data T z.code.1) := by
    rw [← hz]
    exact Lock.print _
  have hi : Extended (Lock T) n z.code.2.2
      (z.route.apply (gates (data T) z.code)) := by
    unfold gates
    split
    · have h := ((Route.inverse Route.start).compose z.route).billed h₀
      rw [Route.apply_compose] at h
      exact h
    · exact z.route.billed h₀
  unfold Interval.rendered Interval.ordinary
  simpa only [Nat.add_zero,List.nil_append] using
    (Billed.gates z.before).seq (Billed.call hi)

structure Atlas (T : Machine) where
  width : ℕ → ℕ
  cell : ∀ i, Interval T (width i)
  plain : Machine
  active : ℕ → Bool
  good : ∀ i, active i → (cell i).code.2.2.unpair.1 = (cell i).code.1

namespace Atlas
variable (p : Atlas T)
def machine := select (fun i => intervalBox (p.cell i)) p.plain p.active
def labels (i : ℕ) := if p.active i then [(p.cell i).code.2.2] else []
def toll (i : ℕ) := if p.active i then (p.cell i).ordinary else (p.plain i).2.length

theorem printed (ht : Printed T)
    (hp : Printed (fun j => ⟨p.width j,(p.cell j).before⟩))
    (ha : Fast (fun j => (p.cell j).code)) (f : ℕ → ℕ → ℕ)
    (hf : Fast (fun i : ℕ × ℕ => f i.1 i.2))
    (he : ∀ i j, ((p.cell i).route.index j).val = f i j.val)
    (hc : Fast (fun j => (p.cell j).route.mirroredBit))
    (hb : Fast (fun j => (p.cell j).route.reverse))
    (hu : Printed p.plain) (hs : Fast p.active) : Printed p.machine :=
  selector (interval_printed p.cell ht hp ha f hf he hc hb) hu hs

theorem billed (i : ℕ) :
    Billed (Extended (Lock T)) (p.machine i).2 (p.toll i) (p.labels i) := by
  let Bill (c : Σ n, Circuit n) := Billed (Extended (Lock T)) c.2 (p.toll i) (p.labels i)
  change Bill (if p.active i then intervalBox (p.cell i) else p.plain i)
  by_cases h : p.active i
  · rw [if_pos h]
    dsimp only [Bill]
    rw [toll,labels,if_pos h,if_pos h]
    exact interval_billed (p.cell i) (p.good i h)
  · rw [if_neg h]
    dsimp only [Bill]
    rw [toll,labels,if_neg h,if_neg h]
    exact Billed.gates _

end Atlas
end FourierSchur.MainSpacePrint

end
end

-- Recursive Transform Serial
section

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform.Terminal
open RecursionNodePrint (sweep first spread mass mass_append mass_single mass_nil empty freeze
  usable usable_iff child_usable)
open RecursionNode (fourierChildren)
open EffectiveLibraryBits A2TM TMList
open RowCircuitGenerator (Ticket)
variable {L m W A d : ℕ}

open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (Address clock cost natural valid)
open TransformReduction (Machine data widths)
open EffectiveLibraryTime
open Model Model.Generation
open SKInput (Slot description)
open Polynomial (X eval_X)

open RowCircuitGenerator (block register padding padding_size block_length fits gates
  output_padding block_stream header header_fast)
open SmallEraseTM (Stream)
variable {T : Machine} {x : Instance}
namespace Serial

def width (T : Machine) (s : Instance → List Address) (x : Instance) :=
  register (widths T) (s x)

theorem fits_pad (T : Machine) (s : Instance → List Address) (x : Instance) :
    SmallCycleControl.registers 0 ≤ width T s x := le_max_left ..

def calls (T : Machine) (s : Instance → List Address) (x : Instance) : Circuit (width T s x) :=
  padding (fits_pad T s x) (natural x) ++ block (data T) (width T s x) (s x)

def volume (T : Machine) (s : Instance → List Address) (x : Instance) :=
  ((s x).map (fun z => (T z.1).2.length)).sum

theorem calls_length (T : Machine) (s : Instance → List Address) (x : Instance) :
    (calls T s x).length = 2*natural x + volume T s x := by
  rw [calls,List.length_append,padding_size,block_length (N:=width T s x) (data T)
    (s x) (fun _ h => fits _ h)]
  rfl

def fee (T : Machine) (s : Instance → List Address) (q : Instance × ℕ) :=
  cost q + volume T s q.1

theorem printed (s : Instance → List Address) (hs : Writes cost (query params) (fun q => code (Rows.mk (s q.1))))
    (hu : InteractionLayerNext.Printed T) :
    ∃ S : ∀ a : Address, List (Slot ((T a.1).1)),
      (∀ a, (S a).map Slot.g = gates (data T) a) ∧
      Writes (fee T s) (query params) (fun q =>
        code (Rows.mk ((s q.1).map fun a => description (S a) q.2))) := by
  have h := fast_id (α:=Address)
  have hf (q : Instance × ℕ) : cost q ≤ X.eval (fee T s q) := by
    rw [eval_X]
    exact Nat.le_add_right _ _
  exact RowCircuitGenerator.describe_list (p:=Prod.snd)
    (jobs:=fun q : Instance × ℕ => s q.1)
    hu.2.1 h.fst h.snd.fst (RowCircuitGenerator.public_bits.reindex id X hf)
    (hs.reindex id X hf)
    (fun _ _ hh => (RowCircuitGenerator.single_length (data T) hh).trans (Nat.le_add_left _ _))

theorem uniform_calls (s : Instance → List Address) (hs : Writes cost (query params) (fun q => code (Rows.mk (s q.1))))
    (hu : InteractionLayerNext.Printed T) :
    Uniform params (fun x => width T s x) (calls T s) := by
  obtain ⟨S,hS,hw⟩ := printed s hs hu
  obtain ⟨y,hy,hs⟩ := output_padding
  let d (q : Instance × ℕ) := Rows.mk ((s q.1).map fun a => description (S a) q.2)
  have hh := (TMPlaceCore.fast_unsigned.comp header_fast).apply (u:=d) hw
  have hb := RowCircuitGenerator.body_fast.apply (u:=d) hw
  have hp : Writes (fee T s) (query params) y :=
    hy.reindex id X (fun q => by rw [eval_X]; exact Nat.le_add_right _ _)
  have he : Writes (charge params (calls T s)) (query params)
      (fun q => unsigned (header (d q)) ++ (y q ++ RowCircuitGenerator.body (d q))) := by
    refine (hh.append (hp.append hb)).reindex id X ?_
    intro q
    simp only [id,eval_X,fee,cost,charge,calls_length]
    omega
  apply (uniform_iff _ _).mpr
  refine ⟨_,he,?_⟩
  intro q
  have ht : Stream q.2 (calls T s q.1) (y q ++ RowCircuitGenerator.body (d q)) :=
    (hs q (width T s q.1) (fits_pad T s q.1)).append
      (block_stream (data T) S hS _ (fun _ h => fits _ h) q.2)
  obtain ⟨ts,hd,ht⟩ := ht
  have h : header (d q) = width T s q.1 := by
    simp only [header,d,width,register,List.map_map,Function.comp_def,description,
      TMParse.number_unsigned,widths]
  exact ⟨ts,hd,congrArg₂ List.append (congrArg unsigned h) ht⟩

end Serial
end FourierSchur.RecursiveTransform.Terminal

end
end

-- Main Space Print Serial
section

/-! Flatten the actual intervals with their layouts intact. A row may
hold an arbitrary number of calls. In particular a purely ordinary row
is charged even though its label list is empty. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainSpacePrint
open Model QueryPhysical EffectiveLibraryBits EffectiveLibraryTime TMList
open TransformReduction (Machine widths data)
open RowCircuitGenerator (Address gates block lineGate cost natural valid clock eps)
open InteractionLayerNext (Printed)
open RowEncoding (Lock names count)
open RecursiveTransform.Terminal
open FourierSchur.Uniform (Instance params)
variable {T : Machine}

structure Page (T : Machine) where
  machine : Machine
  toll : ℕ → ℕ
  labels : ℕ → List ℕ
  billed : ∀ i, Billed (Extended (Lock T)) (machine i).2 (toll i) (labels i)

def Atlas.page (p : Atlas T) : Page T := ⟨p.machine,p.toll,p.labels,p.billed⟩

namespace Page
variable (p : Page T)

def trace (a : Address) := if a.2.1 then (p.labels a.1).reverse else p.labels a.1
def logbook (l : List Address) := l.flatMap p.trace
def charge (l : List Address) := (l.map fun a => p.toll a.1).sum

theorem line_bill {N : ℕ} (a : Address) (h : widths p.machine a.1 ≤ N) :
    Billed (Extended (Lock T)) (lineGate (data p.machine) N a) (p.toll a.1) (p.trace a) := by
  rw [lineGate,dif_pos h,gates,trace]
  split
  · exact (p.billed a.1).dagger.place (SmallUniform.widenLayout h)
  · exact (p.billed a.1).place (SmallUniform.widenLayout h)

theorem block_bill {N : ℕ} (l : List Address) (h : ∀ a ∈ l, widths p.machine a.1 ≤ N) :
    Billed (Extended (Lock T)) (block (data p.machine) N l) (p.charge l) (p.logbook l) := by
  induction l with
  | nil => exact .gates []
  | cons a l ih =>
    simp only [block,List.flatMap_cons,charge,List.map_cons,List.sum_cons,logbook]
    exact (p.line_bill a (h _ List.mem_cons_self)).seq
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

variable (s : Instance → List Address)
def width := Serial.width p.machine s
def circuit : ∀ x, Circuit (p.width s x) := Serial.calls p.machine s
def raw (x : Instance) := block (data p.machine) (p.width s x) (s x)

theorem uniform (hs : Writes cost (query params) (fun q => code (Rows.mk (s q.1))))
    (hp : Printed p.machine) : Generation.Uniform params (p.width s) (p.circuit s) :=
  Serial.uniform_calls s hs hp

theorem bill (x : Instance) :
    Billed (Extended (Lock T)) (p.circuit s x)
      (2*natural x + p.charge (s x)) (p.logbook (s x)) := by
  unfold circuit Serial.calls
  rw [← RowCircuitGenerator.padding_size (Serial.fits_pad p.machine s x) (natural x)]
  exact (Billed.gates _).seq (p.block_bill _ (fun _ h => RowCircuitGenerator.fits _ h))

theorem forward (x : Instance) : run (p.circuit s x) = run (p.raw s x) :=
  RowEncoding.no_effect _ _ _

theorem lower {x : Instance} (hx : valid x) : x.1 ≤ (p.circuit s x).length := by
  change x.1 ≤ (Serial.calls p.machine s x).length
  rw [Serial.calls_length,natural,if_pos hx]
  omega

def Performs (K e c : ℕ) :=
  ∀ x : Instance, valid x →
    let Q := GateBounds.narrow Main.data x.1 x.2.1
    ∃ h : Q.wires ≤ p.width s x, p.logbook (s x) = names K x true ∧
      (p.charge (s x) : ℝ) ≤ count (clock K x) x.1 e c ∧
      ∀ y z, Q.valid y z → ‖y‖ = 1 →
        ‖run (p.raw s x) (ReachPad h y) - ReachPad h z‖ ≤ eps x

theorem calibrated {K e c : ℕ} (hp : p.Performs s K e c)
    {x : Instance} (hx : valid x) :
    let Q := GateBounds.narrow Main.data x.1 x.2.1
    ∃ h : Q.wires ≤ p.width s x, ∃ k : ℕ,
      Billed (Extended (Lock T)) (p.circuit s x) k (names K x true) ∧
      (k:ℝ) ≤ 2*(x.1:ℝ) + count (clock K x) x.1 e c ∧
      x.1 ≤ (p.circuit s x).length ∧
      ∀ y z, Q.valid y z → ‖y‖ = 1 →
        ‖run (p.circuit s x) (ReachPad h y) - ReachPad h z‖ ≤ eps x := by
  obtain ⟨h,he,hk,hu⟩ := hp x hx
  have hb := p.bill s x
  rw [he,natural,if_pos hx] at hb
  refine ⟨h,_,hb,?_,p.lower s hx,?_⟩
  · rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact add_le_add le_rfl hk
  · rw [p.forward s x]
    exact hu

end Page
end FourierSchur.MainSpacePrint

end
end

-- Main Space Print Table
section

/-! A single binary table for labelled submachine calls and literal
ordinary subcircuits. The first component of a label specifies its
library row. The full label, including occurrence data, stays in the
bill even when that row is reused. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSpacePrint
open Model QueryPhysical EffectiveLibraryBits TMList SmallUniform
open TransformReduction (Machine Box data widths)
open RowCircuitGenerator (Address)
open InteractionLayerNext (Printed)
open RecursiveTransform (select selector)
open RowEncoding (Lock)
open RecursiveCompiler (leave)
variable {T A P : Machine} {l : List Address} {u : Box}

def coded (T P : Machine) : Machine :=
  select (fun i => P i.unpair.2) (fun i => T i.unpair.2.unpair.1)
    (fun i => decide (i.unpair.1 = 1))

def ordinary (i : ℕ) : Address := (Nat.pair 1 i,false,0)
def token (k : ℕ) : Address := (Nat.pair 0 k,false,0)

theorem print_coded (ht : Printed T) (hp : Printed P) : Printed (coded T P) := by
  have a := uniform_reindex hp.2.1 TMPair.unpair.snd
  have b := uniform_reindex ht.2.1 (TMPair.unpair.fst.comp TMPair.unpair.snd)
  exact selector
    ⟨hp.1.comp TMPair.unpair.snd,a,TMAdjoint.uniform_dagger a⟩
    ⟨ht.1.comp (TMPair.unpair.fst.comp TMPair.unpair.snd),b,TMAdjoint.uniform_dagger b⟩
    (EffectiveLibraryBinary.nat_eq.comp (TMPair.unpair.fst.pair (fast_const 1)))

def table (T P : Machine) : Page T where
  machine := coded T P
  toll i := if i.unpair.1 = 1 then (P i.unpair.2).2.length else 0
  labels i := if i.unpair.1 = 1 then [] else [i.unpair.2]
  billed := by
    intro i
    let B (c : Σ n, Circuit n) := Billed (Extended (Lock T)) c.2
      (if i.unpair.1 = 1 then (P i.unpair.2).2.length else 0)
      (if i.unpair.1 = 1 then [] else [i.unpair.2])
    change B (coded T P i)
    by_cases h : i.unpair.1 = 1
    · have e : coded T P i = P i.unpair.2 := by simp [coded,select,h]
      rw [e]
      simp only [B,if_pos h]
      exact .gates _
    · have e : coded T P i = T i.unpair.2.unpair.1 := by simp [coded,select,h]
      rw [e]
      simp only [B,if_neg h]
      exact .call (.seed (Lock.print _))

theorem draw_ordinary (T P : Machine) (i : ℕ) : Draws (coded T P) [ordinary i] (P i) := by
  have h : coded T P (Nat.pair 1 i) = P i := by simp [coded,select]
  exact h ▸ draw (coded T P) (Nat.pair 1 i)

theorem draw_token (T P : Machine) (i : ℕ) : Draws (coded T P) [token i] (T i.unpair.1) := by
  have h : coded T P (Nat.pair 0 i) = T i.unpair.1 := by simp [coded,select]
  exact h ▸ draw (coded T P) (Nat.pair 0 i)

namespace Page
variable (p : Page T)

def shifted : Page T where
  machine := positioned p.machine
  toll i := p.toll i.unpair.1
  labels i := p.labels i.unpair.1
  billed i := (p.billed i.unpair.1).place (GridFlagAux.turn (Control.flat i.unpair.2 _))

theorem logbook_issue (q : ℕ) (l : List Address) :
    p.shifted.logbook (l.map (issue q)) = p.logbook l := by
  simp only [logbook,List.flatMap_map,trace,shifted,issue,Nat.unpair_pair]
  rfl

theorem charge_issue (q : ℕ) (l : List Address) :
    p.shifted.charge (l.map (issue q)) = p.charge l := by
  simp only [charge,List.map_map,Function.comp_def,shifted,issue,Nat.unpair_pair]

theorem logbook_shift (q : ℕ) (l : List Address) :
    p.logbook (l.map (shift q)) = p.logbook l := by
  simp only [logbook,List.flatMap_map,trace,shift]
  rfl

theorem charge_shift (q : ℕ) (l : List Address) : p.charge (l.map (shift q)) = p.charge l := by
  simp only [charge,List.map_map,Function.comp_def,shift]

theorem logbook_back (l : List Address) :
    p.logbook (backward l) = (p.logbook l).reverse := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have he : backward (a::l) = backward l ++ [invert a] := by simp [backward]
    have hi : p.trace (invert a) = (p.trace a).reverse := by
      cases h : a.2.1 <;> simp [trace,invert,h]
    rw [he]
    unfold logbook at *
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      ih,hi,List.reverse_append]

theorem charge_back (l : List Address) : p.charge (backward l) = p.charge l := by
  simp only [backward,charge,List.map_map,Function.comp_def,invert,List.map_reverse,
    List.sum_reverse]

end Page
end FourierSchur.MainSpacePrint

end
end
