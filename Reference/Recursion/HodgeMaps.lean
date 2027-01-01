import Reference.Recursion.HodgeOrbits

-- Recursive Compiler Hodge Maps
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem digit_limit (hd : d≤n+n) : bits d ≤ B n+1 := by sorry

theorem payload_limit (hd : d≤n+n) : digitLength n d ≤ scale n := by sorry

theorem step_limit (hn : 2≤n) (hd : d≤n+n) (ha : a≤2*(B n+1)) :
    step n d a ≤ 100*scale n := by sorry

theorem route_cost (hn : 2≤n) (hd : 2≤d) (hd' : d≤n+n) (hv : v≤n+n) :
    (route hn hd v).1 + (route hn hd v).2.length ≤ 5400*scale n := by sorry

end FourierSchur.RecursiveCompiler.Alternating

end
end

-- Recursive Compiler Hodge Stage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    PortAction (route hn (d:=d+n) (by omega) (v+n)).2 (left (n:=n) (d:=d) (v:=v)) right 0 := by sorry

theorem spread_route (hn : 2≤n) (d v : ℕ) :
    PortAction (route hn (d:=d+n) (by omega) (v+n)).2
      (waiting (n:=n) (d:=d) (v:=v)) spread 0 := by sorry

theorem insert (hn : 2≤n) (d v : ℕ) (hq : 0<q) :
    PortAction (leave (digitLength n (d+n)) (program n (v+n) q)).2
      (rawKet (n:=n) (d:=d) (v:=v)) waiting (1/(q:ℝ)) := by sorry

end FourierSchur.RecursiveCompiler.Alternating

end
end

-- Recursive Compiler Hodge State
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Printed (fun j => device (hn j) (g j) (u j) (e j)) := by sorry

theorem action (hn : 2≤n) (d v : ℕ) (hq : 0<q) :
    PortAction (device hn d v q).2 (rawKet (n:=n) (d:=d) (v:=v)) spread (1/(q:ℝ)) := by sorry

theorem inverse_action (hn : 2≤n) (d v : ℕ) (hq : 0<q) :
    PortAction (dagger (device hn d v q).2) (spread (n:=n) (d:=d) (v:=v)) rawKet (1/(q:ℝ)) := by sorry

theorem cost (hn : 2≤n) (hd : d≤n) (hv : v≤n) (q : ℕ) :
    (device hn d v q).1 + (device hn d v q).2.length ≤
      2*price n (v+n) q + 5401*Grid.scale n := by sorry

end FourierSchur.RecursiveCompiler.Alternating

end
end
