import FourierSchur.Recursion.HodgeOrbits

-- Recursive Compiler Hodge Maps
section

/-! Both directions of the classical computation are charged once
in the reversible implementation, including taps, ancillas and erasure. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Alternating
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {σ : Perm n} {x : Word n d} {m : Word n v}
open Grid (scale)

theorem digit_limit (hd : d≤n+n) : bits d ≤ B n+1 :=
  (Nat.clog_mono_right 2 (show d≤n+n+1 by omega)).trans (Grid.twice n)
theorem payload_limit (hd : d≤n+n) : digitLength n d ≤ scale n :=
  Nat.mul_le_mul_left _ ((digit_limit hd).trans (Nat.le_self_pow (by decide) _))

theorem step_limit (hn : 2≤n) (hd : d≤n+n) (ha : a≤2*(B n+1)) :
    step n d a ≤ 100*scale n := by
  have g : joinMass n a (bits d) ≤ 4*scale n := by
    change n*(a+bits d+B n+1)*(B n)^2 ≤ _
    have h := digit_limit hd
    calc
      _ ≤ n*(4*(B n+1))*(B n+1)^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
          (Nat.pow_le_pow_left (Nat.le_succ _) _)
      _ = _ := by change _ = 4*(n*(B n+1)^3); ring
  exact (stableCost_bound hn _ _).trans ((Nat.mul_le_mul_left 25 g).trans (by omega))

theorem route_cost (hn : 2≤n) (hd : 2≤d) (hd' : d≤n+n) (hv : v≤n+n) :
    (route hn hd v).1 + (route hn hd v).2.length ≤ 5400*scale n := by
  have u := (Grid.basics n).1
  have w : W n ≤ 5*scale n := by
    change (n*4+1)*B n ≤ _
    have hb : n*B n ≤ scale n := Nat.mul_le_mul_left _
      ((Nat.le_succ _).trans (Nat.le_self_pow (by decide) _))
    calc
      _ ≤ (5*n)*B n := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hb
  have a := payload_limit hd'
  have b := payload_limit hv
  have p : pre n d v ≤ 7*scale n := by
    change digitLength n d + (digitLength n v + W n) ≤ _
    omega
  have r : post n d v ≤ 2*scale n := by unfold post; omega
  have c := step_limit (a:=B n) hn hd' (by omega)
  have e := step_limit (a:=span d v) hn hd' (by
    unfold span
    have := digit_limit hd'
    have := digit_limit hv
    omega)
  have h : (shuffle hn hd v).count+(recover hn hd v).count ≤ 400*scale n+2 := by
    change step n d (B n)+step n d (B n)+(step n d (span d v)+step n d (B n)+2) ≤ _
    omega
  have l : (route hn hd v).2.length ≤
      12*((shuffle hn hd v).count+(recover hn hd v).count)+pre n d v+2*post n d v :=
    codec_fee _ _
  change pre n d v + post n d v + (shuffle hn hd v).count + (recover hn hd v).count + 3 +
    (route hn hd v).2.length ≤ _
  omega

end FourierSchur.RecursiveCompiler.Alternating

end
end

-- Recursive Compiler Hodge Stage
section

/-! Exact action on a normalized antisymmetric sum, simultaneously
over all possible lengths, ordered fillings, and column words. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Alternating
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {σ : Perm n} {x : Word n d} {m : Word n v}
open CosetPad (pad perm)
open RectShift (front front_ket)
open RectMiddle (front_sum front_smul)

structure Filling (n d v : ℕ) where
  len : ℕ
  bound : len ≤ n
  cols : Word len v
  rows : Word len d
  asc : Monotone cols
  strict : HodgeCode.ordered cols rows

variable (i : Filling n d v)
def column := pad i.bound i.cols
def values := pad i.bound i.rows
def rawKet := front (data (values i)) (entry (column i))
def waiting := front (data (values i)) (alternant i.bound i.cols)
def target (x : Word i.len d) := ket (pair (column i) (pad i.bound x))
def spread := HodgeData.wedge i.cols i.rows (target i)

abbrev Orbit (n d v : ℕ) := Σ i : Filling n d v, Stab i.cols
def left (j : Orbit n d v) := ket (frame (column j.1) (values j.1) (perm j.1.bound j.2.val))
def right (j : Orbit n d v) := target j.1 (j.1.rows ∘ j.2.val)

theorem exact_route (hn : 2≤n) (d v : ℕ) :
    PortAction (route hn (d:=d+n) (by omega) (v+n)).2 (left (n:=n) (d:=d) (v:=v)) right 0 := by
  have hd : 2≤d+n := by omega
  refine PortAction.of_exact (fits hn hd (v+n)).1 (fits hn hd (v+n)).2 ?_
  rintro ⟨s,p⟩
  have hp : column s ∘ perm s.bound p.val = column s := by
    unfold column
    rw [CosetPad.pad_comp,p.property]
  have hs : StrictMono (HodgePermute.key (column s) (values s)) :=
    HodgePermute.strict_pad s.bound s.cols s.rows s.asc s.strict
  have u := apply_route hn hd hp hs
  unfold values at u
  rw [CosetPad.pad_comp] at u
  exact u

theorem spread_route (hn : 2≤n) (d v : ℕ) :
    PortAction (route hn (d:=d+n) (by omega) (v+n)).2
      (waiting (n:=n) (d:=d) (v:=v)) spread 0 := by
  have h := (exact_route hn d v).superpose (Y:=Filling n d v)
    (J:=fun j => Stab j.cols) (fun j p => ⟨j,p⟩)
    (fun j p => Coset.amp (Stab j.cols) * RectSpec.sign p.val)
  unfold waiting spread
  simp only [alternant,front_sum,front_smul,front_ket,spread,HodgeData.wedge,smul_smul]
  exact h

theorem insert (hn : 2≤n) (d v : ℕ) (hq : 0<q) :
    PortAction (leave (digitLength n (d+n)) (program n (v+n) q)).2
      (rawKet (n:=n) (d:=d) (v:=v)) waiting (1/(q:ℝ)) := by
  let f := fun i : Filling n d v => CosetPad.sorted i.bound ⟨i.cols,i.asc⟩
  have h := ((program_run hn (d:=v+n) (by omega) hq).reindex f).carry
    (by positivity) (fun j => data (values j))
  have e (j : Filling n d v) : signed (f j).val = alternant j.bound j.cols :=
    signed_pad j.bound j.cols j.asc
  simp only [Function.comp_apply,e] at h
  exact h

end FourierSchur.RecursiveCompiler.Alternating

end
end

-- Recursive Compiler Hodge State
section

/-! Full implementation of the padded wedge preparation. The length
is quantum data. Neither the forward nor the inverse generator reads it. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Alternating
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {σ : Perm n} {x : Word n d} {m : Word n v}
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability SmallEraseTM
variable {f g u l e : ℕ → ℕ} {R : ℕ → DataBank}
open InteractionLayerNext (chain_width chain_length)

def prepare (_hn : 2≤n) (d v q : ℕ) :=
  leave (digitLength n (d+n)) (program n (v+n) q)
def device (hn : 2≤n) (d v q : ℕ) :=
  chain (prepare hn d v q) (route hn (d:=d+n) (by omega) (v+n))

theorem printed (hf : Fast f) (hg : Fast g) (hu : Fast u) (he : Fast e)
    (hn : ∀ j, 2≤f j) :
    Printed (fun j => device (hn j) (g j) (u j) (e j)) := by
  have h (l : ℕ → ℕ) (j : ℕ) : 2≤l j+f j := (hn j).trans (Nat.le_add_left _ _)
  exact chain_printed
    (leave_printed (digitLength_fast hf (nplus hg hf))
      (program_print hf (nplus hu hf) he hn (h u)))
    (route_print hf (nplus hg hf) (nplus hu hf) hn (h g))

theorem action (hn : 2≤n) (d v : ℕ) (hq : 0<q) :
    PortAction (device hn d v q).2 (rawKet (n:=n) (d:=d) (v:=v)) spread (1/(q:ℝ)) := by
  have h := chain_action (c:=prepare hn d v q)
    (c':=route hn (d:=d+n) (by omega) (v+n)) (insert hn d v hq) (spread_route hn d v)
  rw [add_zero] at h
  exact h

theorem inverse_action (hn : 2≤n) (d v : ℕ) (hq : 0<q) :
    PortAction (dagger (device hn d v q).2) (spread (n:=n) (d:=d) (v:=v)) rawKet (1/(q:ℝ)) :=
  (action hn d v hq).symm

theorem cost (hn : 2≤n) (hd : d≤n) (hv : v≤n) (q : ℕ) :
    (device hn d v q).1 + (device hn d v q).2.length ≤
      2*price n (v+n) q + 5401*Grid.scale n := by
  have a := payload_limit (n:=n) (d:=d+n) (by omega)
  obtain ⟨l,w⟩ := budget hn (d:=v+n) (by omega) q
  have h := route_cost hn (d:=d+n) (v:=v+n) (by omega) (by omega) (by omega)
  unfold device prepare
  rw [chain_length,leave_length,chain_width]
  change max (digitLength n (d+n) + (program n (v+n) q).1) _ + _ ≤ _
  omega

end FourierSchur.RecursiveCompiler.Alternating

end
end
