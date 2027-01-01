import FourierSchur.AlphabetCircuits.GridSurround
import FourierSchur.AlphabetCircuits.DensePair
import FourierSchur.SchurTransform.LabelConversion

-- Main Install Script
section

/-! Binary printer for the complete forward and reversed coin schedule.
Every reversal toggles the direction of each primitive gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 670000
noncomputable section
namespace FourierSchur.MainInstall.Hook.Schedule
open TMList A2TM EffectiveLibraryBits
open Polynomial (X eval_X eval_mul eval_add eval_ofNat)
abbrev Token := Ix × Bool
abbrev Register := Ix × Rows Token

def home : Token := (⟨0⟩,false)
def testQ : Token := (⟨1⟩,false)
def testP : Token := (⟨2⟩,false)
def draw (k : ℕ) : Token := (⟨k+3⟩,false)
def flip (a : Token) : Token := (a.1,!a.2)
def invert (l : List Token) := l.reverse.map flip
def attach (l : List Token) := l ++ [testQ] ++ invert l ++ [testP] ++ l
def script : ℕ → List Token :=
  Nat.rec (motive:=fun _ => List Token) [home] (fun k prev => attach (prev ++ [draw k]))

theorem script_start : script 0 = [home] := rfl
theorem script_next (k : ℕ) : script (k+1) = attach (script k ++ [draw k]) := rfl

def advance (s : Register) : Register :=
  (⟨s.1.val+1⟩,⟨attach (s.2.vals ++ [draw s.1.val])⟩)

def status (k : ℕ) : Register := (⟨k⟩,⟨script k⟩)

theorem steps (k : ℕ) : advance^[k] (status 0) = status k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    rfl

theorem length_step (k : ℕ) : (script (k+1)).length = 3*(script k).length + 5 := by
  simp only [script_next,attach,invert,List.length_append,List.length_map,List.length_reverse,
    List.length_singleton]
  omega

theorem length_limit (k : ℕ) : (script k).length+3 ≤ 3^k*4 := by
  induction k with
  | zero => simp [script_start]
  | succ k ih => rw [length_step,pow_succ',mul_assoc]; omega

theorem max_index (k : ℕ) (a : Token) (ha : a ∈ script k) : a.1.val ≤ k+2 := by
  induction k generalizing a with
  | zero =>
    rw [script_start,List.mem_singleton] at ha
    subst a
    decide
  | succ k ih =>
    have h₁ : ∀ t ∈ script k ++ [draw k], t.1.val ≤ k+1+2 := by
      intro t ht
      rcases List.mem_append.mp ht with h|h
      · exact (ih t h).trans (by omega)
      · rw [List.mem_singleton] at h
        subst t
        exact le_rfl
    rw [script_next,attach] at ha
    rcases List.mem_append.mp ha with h|h
    · rcases List.mem_append.mp h with h|h
      · rcases List.mem_append.mp h with h|h
        · rcases List.mem_append.mp h with h|h
          · exact h₁ a h
          · rw [List.mem_singleton] at h
            subst a
            change 1 ≤ _
            omega
        · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
          exact h₁ t (List.mem_reverse.mp ht)
      · rw [List.mem_singleton] at h
        subst a
        change 2 ≤ _
        omega
    · exact h₁ a h

theorem tape_bound (k : ℕ) (l : List Token) (h : ∀ t ∈ l, t.1.val ≤ k+2) :
    size (Rows.mk l) ≤ l.length*(4*k+13) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons t l ih =>
    have ha := h t List.mem_cons_self
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have he : size (Rows.mk (t::l)) = 2*size t+1+size (Rows.mk l) := by
      change (store code (t::l)).length = _
      rw [store_cons,pack_length]
      rfl
    rcases t with ⟨i,b⟩
    rw [he,size_pair,size_bool,size_ix,List.length_cons,add_mul,one_mul]
    change i.val ≤ _ at ha
    omega

theorem status_bound (k : ℕ) :
    size (status k) ≤ 2*k+1+(3^k*4)*(4*k+13) := by
  rw [status,size_pair,size_ix]
  exact Nat.add_le_add_left ((tape_bound k _ (max_index k)).trans
    (Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans (length_limit k)))) _

theorem advance_fast : Fast advance := by
  have h := fast_id (α:=Register)
  have k := Small.of_fast h.fst
  have ht := fast_singleton.comp ((show Fast (fun z : Register => Ix.mk (z.1.val+3))
    from k.add (Small.const 3)).pair (fast_const false))
  have hi := fast_id (α:=Token)
  have hv := fast_append.comp (h.snd.pair ht)
  have hb := (TMWord.fast_map_each (hi.fst.pair hi.snd.not)).comp
    (TMWord.fast_reverse.comp hv)
  have h₁ := fast_append.comp (hv.pair (fast_const (Rows.mk [testQ])))
  have h₂ := fast_append.comp (h₁.pair hb)
  have h₃ := fast_append.comp (h₂.pair (fast_const (Rows.mk [testP])))
  exact Fast.pair (show Fast (fun z : Register => Ix.mk (z.1.val+1)) from
    k.add (Small.const 1)) (fast_append.comp (h₃.pair hv))

theorem script_fast {α : Type} [Data α] {j p : α → ℕ} (hj : Small j) (hp : Small p)
    (hh : ∀ x, 3^j x ≤ p x) : Fast (fun x => Rows.mk (script (j x))) := by
  obtain ⟨P,hP⟩ := hj.bound
  obtain ⟨Q,hQ⟩ := hp.bound
  have h := EffectiveLibraryBits.iterate hj.digits (fast_const (status 0))
    advance_fast (2*P+1+(Q*4)*(4*P+13)) (by
      intro x k hk
      rw [List.length_replicate] at hk
      rw [steps]
      have h₁ := hk.trans (hP x)
      have h₂ := (Nat.pow_le_pow_right (by decide : 0<3) hk).trans ((hh x).trans (hQ x))
      refine (status_bound k).trans ?_
      simp only [eval_add,eval_mul,eval_ofNat,Polynomial.eval_one]
      gcongr)
  simp only [List.length_replicate,steps] at h
  exact h.snd

end FourierSchur.MainInstall.Hook.Schedule

end
end
