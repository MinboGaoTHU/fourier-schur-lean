import FourierSchur.CircuitPrimitives.TwistFlatChart
import FourierSchur.HarmonicAnalysis.FockUnitaryFlow
import FourierSchur.Foundations.GateBounds
import FourierSchur.Foundations.CircuitModel
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Nat.Factorial.BigOperators
import FourierSchur.Interactions.PhaseLogBounds
import FourierSchur.Fourier.BinaryTransform
import FourierSchur.Foundations.FreeWords
import FourierSchur.HarmonicAnalysis.FockExpansion
import FourierSchur.Arithmetic.ModularOperations
import FourierSchur.Discretization.GridGroverInput

-- Effective Library Join
section

/-!
# Concatenating two polynomial-time tape printers

The combined machine copies the request to two private machines, invokes
each once, removes specified constant prefixes from their answers, and
concatenates the remaining words under a new prefix.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FourierSchur.EffectiveLibraryJoin
open Computability Turing Model.Generation EffectiveLibraryFrame

inductive Op where
  | start | copy | strip | first | second | finish
  deriving DecidableEq

instance : Fintype Op := ⟨{.start,.copy,.strip,.first,.second,.finish},
  by intro o; cases o <;> simp⟩

variable (A B : Machine)

abbrev Bank := A.tm.K ⊕ B.tm.K ⊕ Bool
abbrev Mode := A.tm.Λ ⊕ B.tm.Λ ⊕ Op
abbrev State := A.tm.σ × B.tm.σ × Option Γ'

def alphabet : Bank A B → Type
  | .inl k => A.tm.Γ k
  | .inr (.inl k) => B.tm.Γ k
  | .inr (.inr _) => Γ'

abbrev Cmd := TM2.Stmt (alphabet A B) (Mode A B) (State A B)
abbrev Cfg := TM2.Cfg (alphabet A B) (Mode A B) (State A B)

def banks (s : Stack A.tm.Γ) (t : Stack B.tm.Γ) (x y : Tape) : Stack (alphabet A B)
  | .inl k => s k
  | .inr (.inl k) => t k
  | .inr (.inr false) => x
  | .inr (.inr true) => y

variable {A B}

theorem updateL (s : Stack A.tm.Γ) (t : Stack B.tm.Γ) (x y : Tape)
    (k : A.tm.K) (l : List (A.tm.Γ k)) :
    Function.update (banks A B s t x y) (.inl k) l =
      banks A B (Function.update s k l) t x y := by
  funext i
  rcases i with i|i
  · by_cases h : i = k
    · subst i; rw [Function.update_self]; simp [banks]
    · rw [Function.update_of_ne (by simp [h])]; simp [banks,h]
  · rw [Function.update_of_ne (by simp)]
    rcases i with i|(_|_) <;> rfl

theorem updateR (s : Stack A.tm.Γ) (t : Stack B.tm.Γ) (x y : Tape)
    (k : B.tm.K) (l : List (B.tm.Γ k)) :
    Function.update (banks A B s t x y) (.inr (.inl k)) l =
      banks A B s (Function.update t k l) x y := by
  funext i
  rcases i with i|i|i
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : i = k
    · subst i; rw [Function.update_self]; simp [banks]
    · rw [Function.update_of_ne (by simp [h])]; simp [banks,h]
  · rw [Function.update_of_ne (by simp)]; cases i <;> rfl

theorem updateX (s : Stack A.tm.Γ) (t : Stack B.tm.Γ) (x y z : Tape) :
    Function.update (banks A B s t x y) (.inr (.inr false)) z =
      banks A B s t z y := by
  funext i
  rcases i with i|i|(_|_) <;> rfl

theorem updateY (s : Stack A.tm.Γ) (t : Stack B.tm.Γ) (x y z : Tape) :
    Function.update (banks A B s t x y) (.inr (.inr true)) z =
      banks A B s t x z := by
  funext i
  rcases i with i|i|(_|_) <;> rfl

def blank {K : Type} (Γ : K → Type) : Stack Γ := fun _ => []

def single {M : FinTM2} (k : M.K) (w : List (M.Γ k)) : Stack M.Γ :=
  Function.update (blank M.Γ) k w

theorem single_get {M : FinTM2} (k : M.K) (w : List (M.Γ k)) : single k w k = w := by
  rw [single,Function.update_self]

theorem single_update {M : FinTM2} (k : M.K) (w v : List (M.Γ k)) :
    Function.update (single k w) k v = single k v := by
  rw [single,Function.update_idem,single]

theorem single_nil {M : FinTM2} (k : M.K) : single k [] = blank M.Γ := by
  exact Function.update_eq_self _ _

theorem init_stack (M : FinTM2) (w : List (M.Γ M.k₀)) :
    (initList M w : TM2.Cfg M.Γ M.Λ M.σ).stk = single M.k₀ w := by
  funext i
  by_cases h : i = M.k₀
  · subst i; simp [initList,single_get]
  · rw [single,Function.update_of_ne h]; simp [initList,blank,h]

theorem halt_stack (M : FinTM2) (w : List (M.Γ M.k₁)) :
    (haltList M w : TM2.Cfg M.Γ M.Λ M.σ).stk = single M.k₁ w := by
  funext i
  by_cases h : i = M.k₁
  · subst i; simp [haltList,single_get]
  · rw [single,Function.update_of_ne h]; simp [haltList,blank,h]

variable (A B)

def left : Frame A.tm (alphabet A B) (Mode A B) (State A B) where
  index := .inl
  letter _ := Equiv.refl _
  label l := match l with
    | some v => .inl v
    | none => .inr (.inl B.tm.main)
  save v := (v,B.tm.initialState,none)
  read := Prod.fst
  read_save _ := rfl

def right : Frame B.tm (alphabet A B) (Mode A B) (State A B) where
  index k := .inr (.inl k)
  letter _ := Equiv.refl _
  label l := match l with
    | some v => .inr (.inl v)
    | none => .inr (.inr .strip)
  save v := (A.tm.initialState,v,none)
  read v := v.2.1
  read_save _ := rfl

def storeL (t : Stack B.tm.Γ) : Storage (left A B) where
  store s := banks A B s t [] []
  at_index s i := by change s i = (s i).map id; rw [List.map_id]
  update s i w := by
    change _ = Function.update (banks A B s t [] []) (.inl i) (w.map id)
    rw [List.map_id,updateL]

def storeR (s : Stack A.tm.Γ) : Storage (right A B) where
  store t := banks A B s t [] []
  at_index t i := by change t i = (t i).map id; rw [List.map_id]
  update t i w := by
    change _ = Function.update (banks A B s t [] []) (.inr (.inl i)) (w.map id)
    rw [List.map_id,updateR]

def idle : State A B := (A.tm.initialState,B.tm.initialState,none)

def jump (l : Mode A B) : Cmd A B :=
  .load (fun _ => idle A B) (.goto (fun _ => l))

def loop (o : Op) : Cmd A B := jump A B (.inr (.inr o))

def takeOne (k : Bank A B) (f : alphabet A B k → Γ') (yes no : Cmd A B) : Cmd A B :=
  .pop k (fun _ a => (A.tm.initialState,B.tm.initialState,a.map f))
    (.branch (fun v => v.2.2.isSome) yes no)

def discard (k : Bank A B) : ℕ → Cmd A B → Cmd A B
  | 0, q => q
  | n+1, q => .pop k (fun v _ => v) (discard k n q)

def literal : Tape → Cmd A B → Cmd A B
  | [], q => q
  | i::is, q => literal is (.push (.inr (.inr true)) (fun _ => i) q)

def current (v : State A B) : Γ' := v.2.2.getD .comma

def program (m n : ℕ) (pre : Tape) : Mode A B → Cmd A B
  | .inl l => (left A B).translate (A.tm.m l)
  | .inr (.inl l) => (right A B).translate (B.tm.m l)
  | .inr (.inr .start) => takeOne A B (.inr (.inr false)) id
      (.push (.inr (.inr true)) (current A B) (loop A B .start)) (loop A B .copy)
  | .inr (.inr .copy) => takeOne A B (.inr (.inr true)) id
      (.push (.inl A.tm.k₀) (fun v => A.inputAlphabet.symm (current A B v))
        (.push (.inr (.inl B.tm.k₀)) (fun v => B.inputAlphabet.symm (current A B v))
          (loop A B .copy))) (jump A B (.inl A.tm.main))
  | .inr (.inr .strip) =>
      discard A B (.inl A.tm.k₁) m
        (discard A B (.inr (.inl B.tm.k₁)) n (loop A B .first))
  | .inr (.inr .first) => takeOne A B (.inl A.tm.k₁) A.outputAlphabet
      (.push (.inr (.inr false)) (current A B) (loop A B .first)) (loop A B .second)
  | .inr (.inr .second) => takeOne A B (.inr (.inl B.tm.k₁)) B.outputAlphabet
      (.push (.inr (.inr false)) (current A B) (loop A B .second)) (loop A B .finish)
  | .inr (.inr .finish) => takeOne A B (.inr (.inr false)) id
      (.push (.inr (.inr true)) (current A B) (loop A B .finish))
      (literal A B pre (.load (fun _ => idle A B) .halt))

def machine (m n : ℕ) (pre : Tape) : FinTM2 :=
  let _ := A.tm.kFin
  let _ := B.tm.kFin
  let _ := A.tm.ΛFin
  let _ := B.tm.ΛFin
  let _ := A.tm.σFin
  let _ := B.tm.σFin
  { K := Bank A B
    k₀ := .inr (.inr false)
    k₁ := .inr (.inr true)
    Γ := alphabet A B
    Γk₀Fin := inferInstanceAs (Fintype Γ')
    Λ := Mode A B
    main := .inr (.inr .start)
    σ := State A B
    initialState := idle A B
    m := program A B m n pre }

def joined (m n : ℕ) (pre : Tape) : Machine where
  tm := machine A B m n pre
  inputAlphabet := Equiv.refl Γ'
  outputAlphabet := Equiv.refl Γ'

theorem joined_finite (ha : ∀ k, Finite (A.tm.Γ k)) (hb : ∀ k, Finite (B.tm.Γ k))
    (m n : ℕ) (pre : Tape) : ∀ k, Finite ((joined A B m n pre).tm.Γ k) := by
  rintro (i|i|i)
  · exact ha i
  · exact hb i
  · exact inferInstanceAs (Finite Γ')

set_option maxHeartbeats 90000

variable (m n : ℕ) (pre : Tape)

def ins (x : Tape) : Stack A.tm.Γ := single A.tm.k₀ (x.map A.inputAlphabet.symm)
def outs (x : Tape) : Stack A.tm.Γ := single A.tm.k₁ (x.map A.outputAlphabet.symm)

def atOp (o : Op) (s : Stack A.tm.Γ) (t : Stack B.tm.Γ) (x y : Tape) : Cfg A B :=
  ⟨some (.inr (.inr o)), idle A B, banks A B s t x y⟩

def readState (x y : Tape) : Cfg A B := atOp A B .start (blank _) (blank _) x y
def copyState (x y : Tape) : Cfg A B := atOp A B .copy (ins A y) (ins B y) [] x

def beginA (x : Tape) : Cfg A B :=
  ⟨some (.inl A.tm.main), idle A B, banks A B (ins A x) (ins B x) [] []⟩

def pending (o : Op) (u v x : Tape) : Cfg A B :=
  atOp A B o (outs A u) (outs B v) x []

def deliver (x y : Tape) : Cfg A B := atOp A B .finish (blank _) (blank _) x y
def done (x : Tape) : Cfg A B := ⟨none,idle A B,banks A B (blank _) (blank _) [] x⟩

abbrev executes := Runs (TM2.step (program A B m n pre))

theorem ins_nil : ins A [] = blank A.tm.Γ := by exact single_nil _
theorem outs_nil : outs A [] = blank A.tm.Γ := by exact single_nil _

theorem reading (x y : Tape) :
    executes A B m n pre (x.length+1) (readState A B x y)
      (copyState A B (x.reverse ++ y) []) := by
  induction x generalizing y with
  | nil =>
    apply Runs.step
    rw [readState,atOp,TM2.step,program,takeOne,TM2.stepAux,updateX,copyState,ins_nil,ins_nil]
    rfl
  | cons a x ih =>
    have h : executes A B m n pre 1 (readState A B (a::x) y) (readState A B x (a::y)) := by
      apply Runs.step
      rw [readState,atOp,TM2.step,program,takeOne,TM2.stepAux,updateX]
      change some (TM2.stepAux (.push (.inr (.inr true)) (current A B) (loop A B .start))
        (A.tm.initialState,B.tm.initialState,some a) (banks A B (blank _) (blank _) x y)) = _
      rw [TM2.stepAux,updateY]; rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm (x.length+1)]
    exact h.trans (ih _)

theorem copying (x y : Tape) :
    executes A B m n pre (x.length+1) (copyState A B x y)
      (beginA A B (x.reverse ++ y)) := by
  induction x generalizing y with
  | nil =>
    apply Runs.step
    rw [copyState,atOp,TM2.step,program,takeOne,TM2.stepAux,updateY]
    rfl
  | cons a x ih =>
    have h : executes A B m n pre 1 (copyState A B (a::x) y) (copyState A B x (a::y)) := by
      apply Runs.step
      rw [copyState,atOp,TM2.step,program,takeOne,TM2.stepAux,updateY]
      change some (TM2.stepAux
        (.push (.inl A.tm.k₀) (fun v => A.inputAlphabet.symm (current A B v))
          (.push (.inr (.inl B.tm.k₀)) (fun v => B.inputAlphabet.symm (current A B v))
            (loop A B .copy))) (A.tm.initialState,B.tm.initialState,some a)
            (banks A B (ins A y) (ins B y) [] x)) = _
      rw [TM2.stepAux,updateL,TM2.stepAux,updateR]
      simp only [banks,ins,single_get,single_update]
      rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm (x.length+1)]
    exact h.trans (ih _)

theorem calls {x y z : Tape} {p q : ℕ}
    (ha : Prints A x y p) (hb : Prints B x z q) :
    executes A B m n pre (p+q) (beginA A B x) (pending A B .strip y z []) := by
  have ha' := (left A B).simulate (storeL A B (ins B x)) (program A B m n pre)
    (fun _ => rfl) (b:=p) (u:=initList A.tm (x.map A.inputAlphabet.symm))
    (v:=haltList A.tm (y.map A.outputAlphabet.symm)) ha
  have hb' := (right A B).simulate (storeR A B (outs A y)) (program A B m n pre)
    (fun _ => rfl) (b:=q) (u:=initList B.tm (x.map B.inputAlphabet.symm))
    (v:=haltList B.tm (z.map B.outputAlphabet.symm)) hb
  simp only [Frame.embed,init_stack,halt_stack] at ha' hb'
  exact ha'.trans hb'

theorem discard_left (a u v : Tape) (q : Cmd A B) :
    TM2.stepAux (discard A B (.inl A.tm.k₁) a.length q) (idle A B)
      (banks A B (outs A (a ++ u)) (outs B v) [] []) =
    TM2.stepAux q (idle A B) (banks A B (outs A u) (outs B v) [] []) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [List.length_cons,discard,TM2.stepAux,updateL,← ih]
    simp only [banks,outs,single_get,single_update,List.cons_append,List.map_cons,List.tail_cons]

theorem discard_right (a u v : Tape) (q : Cmd A B) :
    TM2.stepAux (discard A B (.inr (.inl B.tm.k₁)) a.length q) (idle A B)
      (banks A B (outs A u) (outs B (a ++ v)) [] []) =
    TM2.stepAux q (idle A B) (banks A B (outs A u) (outs B v) [] []) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [List.length_cons,discard,TM2.stepAux,updateR,← ih]
    simp only [banks,outs,single_get,single_update,List.cons_append,List.map_cons,List.tail_cons]

theorem strip (a b u v : Tape) :
    executes A B a.length b.length pre 1 (pending A B .strip (a ++ u) (b ++ v) [])
      (pending A B .first u v []) := by
  apply Runs.step
  rw [pending,atOp,TM2.step,program,discard_left,discard_right]
  rfl

theorem first (u v x : Tape) :
    executes A B m n pre (u.length+1) (pending A B .first u v x)
      (pending A B .second [] v (u.reverse ++ x)) := by
  induction u generalizing x with
  | nil =>
    apply Runs.step
    rw [pending,atOp,TM2.step,program,takeOne,TM2.stepAux,updateL]
    simp only [outs,banks,single_get,single_update,List.map_nil,List.tail_nil]
    rfl
  | cons a u ih =>
    have h : executes A B m n pre 1 (pending A B .first (a::u) v x)
        (pending A B .first u v (a::x)) := by
      apply Runs.step
      rw [pending,atOp,TM2.step,program,takeOne,TM2.stepAux,updateL]
      simp only [banks,outs,single_get,single_update,List.map_cons,List.tail_cons,
        List.head?_cons,Option.map_some,Equiv.apply_symm_apply]
      change some (TM2.stepAux (.push (.inr (.inr false)) (current A B) (loop A B .first))
        (A.tm.initialState,B.tm.initialState,some a)
        (banks A B (outs A u) (outs B v) x [])) = _
      rw [TM2.stepAux,updateX]
      rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm (u.length+1)]
    exact h.trans (ih _)

theorem second (v x : Tape) :
    executes A B m n pre (v.length+1) (pending A B .second [] v x)
      (deliver A B (v.reverse ++ x) []) := by
  induction v generalizing x with
  | nil =>
    apply Runs.step
    rw [pending,atOp,TM2.step,program,takeOne,TM2.stepAux,updateR]
    simp only [outs,banks,single_get,single_update,List.map_nil,List.tail_nil]
    rw [single_nil,single_nil]
    rfl
  | cons a v ih =>
    have h : executes A B m n pre 1 (pending A B .second [] (a::v) x)
        (pending A B .second [] v (a::x)) := by
      apply Runs.step
      rw [pending,atOp,TM2.step,program,takeOne,TM2.stepAux,updateR]
      simp only [banks,outs,single_get,single_update,List.map_cons,List.tail_cons,
        List.head?_cons,Option.map_some,Equiv.apply_symm_apply]
      change some (TM2.stepAux (.push (.inr (.inr false)) (current A B) (loop A B .second))
        (A.tm.initialState,B.tm.initialState,some a)
        (banks A B (outs A []) (outs B v) x [])) = _
      rw [TM2.stepAux,updateX]
      rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm (v.length+1)]
    exact h.trans (ih _)

theorem literal_eval (q : Cmd A B) (v : State A B) (x : Tape) :
    TM2.stepAux (literal A B pre q) v (banks A B (blank _) (blank _) [] x) =
      TM2.stepAux q v (banks A B (blank _) (blank _) [] (pre ++ x)) := by
  induction pre generalizing q with
  | nil => rfl
  | cons a pre ih =>
    rw [literal,ih,TM2.stepAux,updateY]
    rfl

theorem finishing (x y : Tape) :
    executes A B m n pre (x.length+1) (deliver A B x y)
      (done A B (pre ++ (x.reverse ++ y))) := by
  induction x generalizing y with
  | nil =>
    apply Runs.step
    rw [deliver,atOp,TM2.step,program,takeOne,TM2.stepAux,updateX]
    change some (TM2.stepAux (literal A B pre (.load (fun _ => idle A B) .halt))
      (idle A B) (banks A B (blank _) (blank _) [] y)) = _
    rw [literal_eval]; rfl
  | cons a x ih =>
    have h : executes A B m n pre 1 (deliver A B (a::x) y) (deliver A B x (a::y)) := by
      apply Runs.step
      rw [deliver,atOp,TM2.step,program,takeOne,TM2.stepAux,updateX]
      change some (TM2.stepAux (.push (.inr (.inr true)) (current A B) (loop A B .finish))
        (A.tm.initialState,B.tm.initialState,some a) (banks A B (blank _) (blank _) x y)) = _
      rw [TM2.stepAux,updateY]; rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm (x.length+1)]
    exact h.trans (ih _)

theorem initial (x : Tape) :
    (initList (machine A B m n pre) x : Cfg A B) = readState A B x [] := by
  have he : (initList (machine A B m n pre) x : Cfg A B).stk =
      banks A B (blank _) (blank _) x [] := by
    funext i
    rcases i with i|i|(_|_) <;> rfl
  exact congrArg (fun s => (⟨some (.inr (.inr .start)),idle A B,s⟩ : Cfg A B)) he

theorem final (x : Tape) :
    (haltList (machine A B m n pre) x : Cfg A B) = done A B x := by
  have he : (haltList (machine A B m n pre) x : Cfg A B).stk =
      banks A B (blank _) (blank _) [] x := by
    funext i
    rcases i with i|i|(_|_) <;> rfl
  exact congrArg (fun s => (⟨none,idle A B,s⟩ : Cfg A B)) he

theorem output {x y : Tape} {b : ℕ}
    (h : executes A B m n pre b (readState A B x []) (done A B y)) :
    Prints (joined A B m n pre) x y b := by
  change Runs (TM2.step (program A B m n pre)) b
    (initList (machine A B m n pre) (x.map (id : Γ' → Γ'))) (haltList (machine A B m n pre) (y.map (id : Γ' → Γ')))
  rw [List.map_id,List.map_id,initial,final]
  exact h

theorem concat {x a b y z : Tape} {p q : ℕ}
    (ha : Prints A x (a ++ y) p) (hb : Prints B x (b ++ z) q) :
    Prints (joined A B a.length b.length pre) x (pre ++ (y ++ z))
      (2*x.length+p+q+2*y.length+2*z.length+6) := by
  let m := a.length
  let n := b.length
  have h₁ := reading A B m n pre x []
  have h₂ := copying A B m n pre x.reverse []
  have h₃ := calls A B m n pre ha hb
  have h₄ := strip A B pre a b y z
  have h₅ := first A B m n pre y z []
  have h₆ := second A B m n pre z y.reverse
  have h₇ := finishing A B m n pre (z.reverse ++ y.reverse) []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.reverse_append,
    List.length_append] at h₁ h₂ h₅ h₇
  have h := (((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).trans h₆).trans h₇
  exact output _ _ _ _ _ (h.mono (by omega))

end FourierSchur.EffectiveLibraryJoin

end
end

-- Design Local Even
section

/-! # Lemma 7.3. Approximating local synthesis by words of even length -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.DesignLocal
open Model
variable {I : Type*} {b K : ℕ} {δ : ℝ}

def letter (S : I → UnitaryOn 2) (b : ℕ) (p : Fin (b-1) × I) : UnitaryOn b :=
  place b p.1 (S p.2)

def EvenCover (S : I → UnitaryOn 2) (K : ℕ) (δ : ℝ) : Prop :=
  ∀ V : UnitaryOn 2, LinearMap.det V.toLinearEquiv.toLinearMap = 1 →
    ∃ w : List (I × I), w.length ≤ K ∧
      ‖difference V (w.map (fun i => S i.1 * S i.2)).prod‖ ≤ δ

theorem mul_error (U V X Y : UnitaryOn b) :
    ‖difference (U*V) (X*Y)‖ ≤ ‖difference U X‖ + ‖difference V Y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖U (V x) - X (Y x)‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (X (V x)) _).trans ?_
  rw [← map_sub,LinearIsometryEquiv.norm_map,add_mul]
  have h := (difference U X).le_opNorm (V x)
  rw [difference_apply,LinearIsometryEquiv.norm_map] at h
  exact add_le_add h ((difference V Y).le_opNorm x)

abbrev Step (b : ℕ) (I : Type*) := (Fin (b-1) × I) × Fin (b-1) × I

def link (S : I → UnitaryOn 2) (b : ℕ) (p : Step b I) :=
  letter S b p.1 * letter S b p.2

def repeatAt (b : ℕ) (j : Fin (b-1)) (i : I × I) : Step b I :=
  ((j,i.1),(j,i.2))

theorem replicate (S : I → UnitaryOn 2) (j : Fin (b-1)) (w : List (I × I)) :
    ((w.map (repeatAt b j)).map (link S b)).prod =
      place b j (w.map (fun i => S i.1 * S i.2)).prod := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons,List.prod_cons,ih,map_mul]
    rfl

theorem local_word (S : I → UnitaryOn 2) (h : EvenCover S K δ)
    (p : Fin (b-1) × Special) :
    ∃ c : List (Step b I), c.length ≤ K ∧
      ‖difference (place b p.1 p.2.val) (c.map (link S b)).prod‖ ≤ δ := by
  obtain ⟨w,hw,ew⟩ := h p.2.val p.2.property
  refine ⟨w.map (repeatAt b p.1),by rwa [List.length_map],?_⟩
  rw [replicate,place_apply,place_apply,extend_error]
  exact ew

theorem lift_word (S : I → UnitaryOn 2) (h : EvenCover S K δ)
    (w : List (Fin (b-1) × Special)) :
    ∃ c : List (Step b I), c.length ≤ w.length*K ∧
      ‖difference (w.map (fun p => place b p.1 p.2.val)).prod
        (c.map (link S b)).prod‖ ≤ (w.length:ℝ)*δ := by
  induction w with
  | nil =>
    refine ⟨[],by simp,?_⟩
    simp [difference]
  | cons p w ih =>
    obtain ⟨u,hu,eu⟩ := local_word S h p
    obtain ⟨v,hv,ev⟩ := ih
    refine ⟨u++v,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]
      omega
    · rw [List.map_cons,List.prod_cons,List.map_append,List.prod_append]
      refine (mul_error _ _ _ _).trans ((add_le_add eu ev).trans (le_of_eq ?_))
      rw [List.length_cons,Nat.cast_add,Nat.cast_one]
      ring

theorem lift_even (S : I → UnitaryOn 2) (hb : 2 ≤ b) (hδ : 0 ≤ δ)
    (h : EvenCover S K δ) (U : UnitaryOn b) :
    ∃ c : List ((Fin (b-1) × I) × (Fin (b-1) × I)), c.length ≤ 256^b*K ∧
      ∃ (V : UnitaryOn b) (z : ℂ), ‖z‖ = 1 ∧ (∀ x, V x = z • U x) ∧
        ‖difference V (c.map (fun p => letter S b p.1 * letter S b p.2)).prod‖ ≤
          (256:ℝ)^b * δ := by
  obtain ⟨w,hw,z,hz,ew⟩ := synthesize_special hb U
  obtain ⟨c,hc,ec⟩ := lift_word S h w
  refine ⟨c,hc.trans (Nat.mul_le_mul_right K hw),_,z,hz,ew,?_⟩
  exact ec.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hδ)

end FourierSchur.DesignLocal

end
end

-- Fock Interaction
section

/-! # Lemma 7.2 on a common dense domain in Hilbert space -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockInteraction

open FourierSchur.Fock FourierSchur.FockWords FourierSchur.Collective
open FourierSchur.FockCoupling FourierSchur.FockExpansion FourierSchur.FockPhysical
open FourierSchur.FockDomain

variable {S I Y : Type*} {g r : ℕ}

def addAux (S I : Type*) (y : Y) : (S → I) ↪ Space S I Y where
  toFun x := (Sum.inl ∘ x, y)
  inj' := by
    intro x z h
    funext a
    exact Sum.inl.inj (congrFun (congrArg Prod.fst h) a)

theorem embed_eq (y : Y) (v : WordSpace S I) :
    embed y v = Finsupp.embDomain (addAux S I y) v := by
  have he : (embed y : WordSpace S I →ₗ[ℂ] _) = Finsupp.lmapDomain ℂ ℂ (addAux S I y) := by
    apply embed_ext
    intro x
    rw [embed_ket, Finsupp.lmapDomain_apply, ket, Finsupp.mapDomain_single]
    rfl
  rw [he, Finsupp.lmapDomain_apply, Finsupp.embDomain_eq_mapDomain]

theorem embed_pairing (y : Y) (v w : WordSpace S I) :
    pairing (embed y v) (embed y w) = pairing v w := by
  simp only [embed_eq, pairing, Finsupp.sum, Finsupp.support_embDomain,
    Finset.sum_map, Finsupp.embDomain_apply_self]

def initial (v : WordSpace S (Letters g r)) : domain (Register S g r) :=
  ontoDomain _ (embed (0 : Occupation g r) v)

theorem initial_inner (v w : WordSpace S (Letters g r)) :
    inner ℂ (initial v : Hilbert (Register S g r)) (initial w : Hilbert (Register S g r)) =
      inner ℂ (inclusion _ v) (inclusion _ w) := by
  change inner ℂ (inclusion _ (embed (0 : Occupation g r) v))
    (inclusion _ (embed (0 : Occupation g r) w)) = _
  rw [hilbert_pairing, hilbert_pairing, embed_pairing]

variable [DecidableEq S]

def target (s t : Finset S) (d : Bool) (v : WordSpace S (Letters g r)) :
    WordSpace S (Letters g r) :=
  ((g : ℂ) * r)⁻¹ • (if d then -(contractSum (units s) (units t) v)
    else swapSum (units s) (units t) v)

def coupling (g r : ℕ) (s t : Finset S) (d : Bool) : Op (Register S g r) :=
  interaction (representation g r s false) (representation g r t d)

theorem on_vacuum (hr : r ≠ 0) (s t : Finset S) (hst : Disjoint s t) (d : Bool)
    (v : WordSpace S (Letters g r)) :
    restrict (coupling g r s t d) (initial v) = initial (target s t d v) := by
  apply Subtype.ext
  unfold initial
  rw [invariant]
  apply congrArg (inclusion _)
  cases d
  · exact fourfold_swap hr s t hst v
  · exact fourfold_contraction hr s t hst v

theorem skew_on_domain (s t : Finset S) (d : Bool) {x : Op (Register S g r)}
    (hx : elementary s t d x) (v w : domain (Register S g r)) :
    inner ℂ (restrict x v : Hilbert (Register S g r)) (w : Hilbert (Register S g r)) =
      -inner ℂ (v : Hilbert (Register S g r)) (restrict x w : Hilbert (Register S g r)) := by
  have h : star x = -x := by
    obtain ⟨a, p, c, h|h⟩ := hx <;> rw [h, physical_skew]
  have hn : restrict (-x) w = -restrict x w := by
    obtain ⟨u, rfl⟩ := (ontoDomain _).surjective w
    apply Subtype.ext
    rw [invariant, Submodule.coe_neg, invariant, act_neg, map_neg]
  rw [star_on_domain, h, hn, Submodule.coe_neg, inner_neg_right]

/-- Both signs of (7.5) and the bounded real degree-four expansion. The
Boolean d selects the defining or the contragredient second word. -/
theorem lemma_7_2 (hr : r ≠ 0) (s t : Finset S) (hst : Disjoint s t) (d : Bool) :
    Dense (domain (Register S g r) : Set (Hilbert (Register S g r))) ∧
    (∀ v : WordSpace S (Letters g r),
      restrict (coupling g r s t d) (initial v) = initial (target s t d v)) ∧
    (∀ x : Op (Register S g r), elementary s t d x → star x = -x) ∧
    ∃ (I : Type) (_ : Fintype I) (f : I → Op (Register S g r)),
      Fintype.card I = 128 ∧ (∀ i, Signed (elementary s t d) 4 (f i)) ∧
      (-Complex.I) • coupling g r s t d = (64:ℂ)⁻¹ • ∑ i, f i := by
  refine ⟨domain_dense _, on_vacuum hr s t hst d, ?_, physical_expansion s t d⟩
  rintro x ⟨a, p, c, h|h⟩ <;> rw [h, physical_skew]

end FourierSchur.FockInteraction

end
end

-- Tensor Orbit
section

/-! # Section 8. Full row stabilizer on the bypassed word -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorOrbit
open Tableaux SlotBlocks Bypass
variable {k a : ℕ} {s : Shape k}

def index (s : Shape k) (i : Fin k) := row (SchurCode.rowMajor s i)

theorem monotone (s : Shape k) : Monotone (index s) := by
  intro i j hij
  rcases Prod.Lex.toLex_le_toLex.mp ((SchurCode.rowMajor_order s).monotone hij)
    with h|⟨h,_⟩
  · exact h.le
  · exact h.le

theorem stable (x : words k a) (P : SYT s) (g : Perm k)
    (hg : Coset.move g (index s) = index s) :
    slots g (encode x P) = encode x P := by
  refine Stabilizer.generated _ (monotone s) (fun σ => slots σ (encode x P) = encode x P)
    rfl ?_ g hg
  intro i j hij he σ hσ
  change slots (Equiv.swap i j) (slots σ (encode x P)) = _
  rw [hσ,row_fixed x P i j hij he]

end FourierSchur.TensorOrbit

end
end

-- Refinement Pad Vector
section

/-! # Lemma 3.1. Complex amplitudes and the height promise after padding -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RefinementPad
open Tableaux Finset

variable {k n d : ℕ} {s : Shape k} (hn : k ≤ n) (G : SSYT s d)

theorem height_bound (hs : height s ≤ d) (hd : 0 < d) :
    height (shape hn s) ≤ d := by
  apply Finset.sup_le
  intro x hx
  let c : Cell (shape hn s) := ⟨x,hx⟩
  change (row c).val + 1 ≤ d
  obtain ⟨a,ha⟩ | ⟨j,hj⟩ := cases_cell hn c
  · rw [ha,old_row]
    exact le_trans (Finset.le_sup (f := fun x : Fin k × Fin k => x.1.val+1) a.property) hs
  · rw [hj,extra_row]
    exact hd

include G in
theorem height_ssyt (hd : 0 < d) : height (shape hn s) ≤ d :=
  height_bound hn (height_le G) hd

variable {R : YoungSystem k} {R' : YoungSystem n}

theorem vector_complex (v : Positive R G) (w : Positive R' (ssyt hn G))
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (F : SYT (shape hn s) → E) :
    (∑ U, (w.coeff U : ℂ) • F U) = ∑ T, (v.coeff T : ℂ) • F (syt hn T) := by
  symm
  apply Fintype.sum_of_injective (syt hn) (syt_injective hn s)
  · intro U hu
    rw [off hn G w _ hu,Complex.ofReal_zero,zero_smul]
  · intro T
    rw [coeff hn G v w]

theorem padded_positive (R : YoungSystem k) (R' : YoungSystem n)
    (U : SYT (shape hn s)) :
    (StripLaw.explicitPositive R' (ssyt hn G)).coeff U =
      ∑ T, if syt hn T = U then (StripLaw.explicitPositive R G).coeff T else 0 := by
  by_cases hu : U ∈ Set.range (syt hn (s:=s))
  · obtain ⟨T,rfl⟩ := hu
    rw [coeff hn G (StripLaw.explicitPositive R G)]
    simp only [(syt_injective hn s).eq_iff,Finset.sum_ite_eq',mem_univ,if_true]
  · rw [off hn G _ _ hu]
    symm
    exact Finset.sum_eq_zero fun T _ => if_neg fun e => hu ⟨T,e⟩

end FourierSchur.RefinementPad

end
end

-- Grid Centers
section

/-! # Appendix E.1. Replacing normalized cell integrals by grid centers

Quantitative bounds for the center-sampling construction described in the proof,
including the cells outside the chosen interval or square. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Finset
open scoped Real
namespace FourierSchur.GridCenters
open FourierSchur.Grid FourierSchur.GridWindow FourierSchur.GridAverages
open FourierSchur.GridGaussian FourierSchur.GridMoments FourierSchur.WaveDerivative

theorem midpoint_estimate {α ι : Type*} [MeasureSpace α] [Fintype ι]
    {t : ι → Set α} {S : Set α} {f : α → ℂ} {F : α → ℝ} {c : ι → ℂ} {v C E : ℝ}
    (ht : ∀ i, MeasurableSet (t i)) (hd : Pairwise (Function.onFun Disjoint t))
    (hv : 0 < v) (hv' : ∀ i, volume.real (t i) = v^2) (ht' : ∀ i, volume (t i) ≠ ⊤)
    (hs : MeasurableSet S) (hs' : volume S ≠ ⊤)
    (hf : ∀ i, IntegrableOn f (t i)) (hi : Integrable F) (hp : ∀ x, 0 ≤ F x) (he : 0 ≤ E)
    (hb : ∀ i, ∀ x ∈ t i, (x ∈ S ∧ ‖f x - c i‖ ≤ C) ∨ ‖f x - c i‖^2 ≤ E * F x) :
    (∑ i, ‖(v:ℂ)⁻¹ * (∫ x in t i, f x) - (v:ℂ) * c i‖^2) ≤
      volume.real S * C^2 + E * (∫ x, F x) := by
  let g := S.indicator (fun _ => C^2)
  let w := fun x => g x + E * F x
  have hg : Integrable g := (integrable_indicator_iff hs).mpr (integrableOn_const hs')
  have hj := hi.const_mul E
  have hw : Integrable w := hg.add hj
  have hn (x : α) : 0 ≤ g x := Set.indicator_nonneg (fun _ _ => sq_nonneg _) x
  refine le_trans ?_ ((sum_cells ht hd hw (fun x => add_nonneg (hn x) (mul_nonneg he (hp x)))).trans_eq ?_)
  · apply sum_le_sum
    intro i _
    have hh : (v:ℂ)⁻¹ * (∫ _ in t i, c i) = (v:ℂ) * c i := by
      rw [setIntegral_const, hv', Complex.real_smul, Complex.ofReal_pow]
      have h₀ : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
      field_simp
    rw [← hh]
    apply cell_average_error (ht i) (ht' i) hv (hv' i) (hf i) (integrableOn_const (ht' i))
      hw.integrableOn
    intro x hx
    rcases hb i x hx with ⟨hsx,hcx⟩ | hu
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg he (hp x))
      rw [show g x = C^2 from Set.indicator_of_mem hsx _]
      exact pow_le_pow_left₀ (norm_nonneg _) hcx 2
    · exact le_add_of_nonneg_of_le (hn x) hu
  · unfold w
    rw [integral_add hg hj, integral_const_mul]
    unfold g
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul]

def mid (h : ℝ) (i : ℤ) : ℝ := (i:ℝ)*h + h/2

theorem mid_mem {h : ℝ} (hh : 0 < h) (i : ℤ) : mid h i ∈ cell h i := by
  unfold mid cell
  rw [Set.mem_Ioc]
  constructor <;> linarith

theorem cell_lipschitz {h : ℝ} (hh : 0 < h) {i : ℤ} {x : ℝ} (hx : x ∈ cell h i)
    {f g : ℝ → ℂ} (hg : Continuous g) (hd : ∀ t, HasDerivAt f (g t) t)
    {L : ℝ} (hb : ∀ t, ‖g t‖ ≤ L) :
    ‖f x - f (mid h i)‖ ≤ L*h := by
  refine (variation hg hd hx (mid_mem hh i)).trans ?_
  refine (setIntegral_mono_on (hg.norm.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc (fun t _ => hb t)).trans_eq ?_
  rw [setIntegral_const, interval_volume _ hh, smul_eq_mul, mul_comm]

theorem plane_variation (u : ℕ) {h : ℝ} (hh : 0 < h) {m j k : ℕ} {p : ℝ × ℝ}
    (hp : p ∈ rectangle m h j k) :
    ‖wave u p - wave u (mid h (index m j),mid h (index m k))‖ ≤ 4*((u:ℝ)+1)*h := by
  let x := mid h (index m j)
  let y := mid h (index m k)
  have h₁ : ‖wave u p - wave u (x,p.2)‖ ≤ 2*((u:ℝ)+1)*h :=
    cell_lipschitz hh hp.1 (f := fun t => wave u (t,p.2))
      ((directional_continuous u 1).comp (continuous_id.prodMk continuous_const))
      (fun t => directional_x u t p.2) (fun t => wave_gradient u norm_one (t,p.2))
  have h₂ : ‖wave u (x,p.2) - wave u (x,y)‖ ≤ 2*((u:ℝ)+1)*h :=
    cell_lipschitz hh hp.2 (f := fun t => wave u (x,t))
      ((directional_continuous u Complex.I).comp (continuous_const.prodMk continuous_id))
      (directional_y u x) (fun t => wave_gradient u Complex.norm_I (x,t))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (wave u (x,p.2)) _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

def kept (w m j : ℕ) : Prop := m-w ≤ j ∧ j < m+w

instance (w m j : ℕ) : Decidable (kept w m j) :=
  inferInstanceAs (Decidable (m-w ≤ j ∧ j < m+w))

def supportI (w : ℕ) (h : ℝ) : Set ℝ := Set.Ioc (-(w:ℝ)*h) ((w:ℝ)*h)

theorem support_volume (w : ℕ) {h : ℝ} (hh : 0 < h) :
    volume.real (supportI w h) = 2*w*h := by
  rw [supportI, Real.volume_real_Ioc, max_eq_left (by
    have : 0 ≤ (w:ℝ)*h := by positivity
    linarith)]
  ring

theorem cell_kept {w m j : ℕ} {h x : ℝ} (hh : 0 < h) (hx : x ∈ cell h (index m j))
    (hk : kept w m j) : x ∈ supportI w h := by
  unfold kept at hk
  have h₁ : -(w:ℤ) ≤ index m j := by unfold index; omega
  have h₂ : index m j + 1 ≤ (w:ℤ) := by unfold index; omega
  have hl : -(w:ℝ) ≤ (index m j:ℝ) := by exact_mod_cast h₁
  have hr : (index m j:ℝ) + 1 ≤ (w:ℝ) := by exact_mod_cast h₂
  exact ⟨(mul_le_mul_of_nonneg_right hl hh.le).trans_lt hx.1,
    hx.2.trans (by linarith [mul_le_mul_of_nonneg_right hr hh.le])⟩

theorem cell_lost {w m j : ℕ} {h x : ℝ} (hh : 0 < h) (hx : x ∈ cell h (index m j))
    (hk : ¬ kept w m j) : ((w:ℝ)*h)^2 ≤ x^2 := by
  unfold kept at hk
  have hd : index m j + 1 ≤ -(w:ℤ) ∨ (w:ℤ) ≤ index m j := by unfold index; omega
  rcases hd with hl | hu
  · have he : (index m j:ℝ) + 1 ≤ -(w:ℝ) := by exact_mod_cast hl
    rw [← neg_sq x]
    exact pow_le_pow_left₀ (by positivity) (by linarith [hx.2, mul_le_mul_of_nonneg_right he hh.le]) _
  · have he : (w:ℝ) ≤ (index m j:ℝ) := by exact_mod_cast hu
    exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right he hh.le).trans hx.1.le) _

theorem tail_weight {r t : ℝ} (hr : r^2 ≤ t) (z : ℂ) :
    ‖z‖^2 ≤ Real.exp (-r^2/2) * (Real.exp (t/2) * ‖z‖^2) := by
  rw [← mul_assoc, ← Real.exp_add]
  exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp_iff.mpr (by linarith))

end FourierSchur.GridCenters

end
end

-- Grid Polar
section

/-! # Appendix E.1. Stability of polar evaluation and the success flag

These estimates handle the factorial, clipping small amplitudes and the
square-root endpoint in the complementary amplitude. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Real
namespace FourierSchur.GridPolar
open FourierSchur.Shears FourierSchur.GridMoments FourierSchur.GridGaussian

def logProduct (u : ℕ) : ℝ := ∑ i ∈ range u, log ((i:ℝ)+1)

theorem log_factorial (u : ℕ) : log (u.factorial:ℝ) = logProduct u := by
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, Real.log_prod]
  · simp [logProduct]
  · intro i _
    positivity

theorem log_sum_error (u : ℕ) {δ : ℝ} (f : ℕ → ℝ)
    (he : ∀ i < u, |f i - log ((i:ℝ)+1)| ≤ δ) :
    |(∑ i ∈ range u, f i) - log (u.factorial:ℝ)| ≤ u*δ := by
  rw [log_factorial, logProduct, ← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s := range u) (fun i hi => he i (mem_range.mp hi))

def radialLog (u : ℕ) (z : ℂ) : ℝ :=
  (u:ℝ)*log ‖z‖ - ‖z‖^2/2 - (log π + logProduct u)/2

def phase (a : ℝ) : ℂ := Complex.exp (Complex.I * (a:ℂ))

def polar (x a : ℝ) : ℂ := (exp x:ℂ) * phase a

theorem phase_norm (a : ℝ) : ‖phase a‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem polar_norm (x a : ℝ) : ‖polar x a‖ = exp x := by
  rw [polar, norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (exp_pos _)]

theorem polar_formula (u : ℕ) {z : ℂ} (hz : z ≠ 0) :
    polar (radialLog u z) ((u:ℝ)*z.arg) = occupation u z := by
  have he : exp (radialLog u z) =
      ‖z‖^u * exp (-‖z‖^2/2) / √(π * u.factorial) := by
    rw [radialLog, ← log_factorial, ← Real.log_mul Real.pi_ne_zero (by positivity),
      ← log_sqrt (by positivity), exp_sub, exp_log (by positivity), sub_eq_add_neg, exp_add,
      exp_nat_mul, exp_log (norm_pos_iff.mpr hz), neg_div]
  have hp : phase ((u:ℝ)*z.arg) = (Complex.exp (z.arg * Complex.I))^u := by
    rw [phase, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  have hc : (‖z‖:ℂ)^u * (Complex.exp (z.arg * Complex.I))^u = z^u := by
    rw [← mul_pow, Complex.norm_mul_exp_arg_mul_I]
  rw [polar, he, hp, occupation, ← hc]
  push_cast
  ring

theorem radial_nonpos (u : ℕ) {z : ℂ} (hz : z ≠ 0) : radialLog u z ≤ 0 := by
  have ht := occupation_modulus u z
  rw [← polar_formula u hz, polar_norm] at ht
  exact exp_le_one_iff.mp ht

theorem polar_origin (u : ℕ) :
    occupation u 0 = if u = 0 then gaussian 0 * gaussian 0 else 0 := by
  cases u with
  | zero =>
    simp [occupation, gaussian, envelope]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg π)]
  | succ u => simp [occupation]

theorem amplitude_error {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |exp x - exp y| ≤ |x-y| := by
  have aux {a b : ℝ} (ha : a ≤ 0) (h : b ≤ a) : exp a - exp b ≤ a-b := by
    have hp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b-a)) (exp_pos a).le
    rw [← exp_add, sub_add_cancel] at hp
    nlinarith [mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr ha) (sub_nonneg.mpr h)]
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux hx h
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux hy h

theorem phase_error (a b : ℝ) : ‖phase a - phase b‖ ≤ |a-b| := by
  have he : phase a - phase b = (phase (a-b) - 1) * phase b := by
    rw [sub_mul, one_mul, phase, phase, phase, ← Complex.exp_add]
    simp only [Complex.ofReal_sub, mul_sub, sub_add_cancel]
  rw [he, norm_mul, phase_norm, mul_one, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem polar_error {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) (a b : ℝ) :
    ‖polar x a - polar y b‖ ≤ |x-y| + |a-b| := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (polar y a) _).trans (add_le_add ?_ ?_)
  · rw [polar, polar, ← sub_mul, norm_mul, phase_norm, mul_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact amplitude_error hx hy
  · rw [polar, polar, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr hy)).trans (phase_error a b)

def clipped (n : ℕ) (x a : ℝ) : ℂ :=
  if x < -(n:ℝ) then 0 else polar (min x 0) a

theorem clipped_modulus (n : ℕ) (x a : ℝ) : ‖clipped n x a‖ ≤ 1 := by
  unfold clipped
  split
  · simp
  · rw [polar_norm]
    exact exp_le_one_iff.mpr (min_le_right _ _)

theorem clipped_error (n : ℕ) {x : ℝ} (hx : x ≤ 0) (y a b : ℝ) :
    ‖polar x a - clipped n y b‖ ≤ |x-y| + |a-b| + tolerance n := by
  have he : |x - min y 0| ≤ |x-y| := by
    rcases le_total y 0 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, sub_zero, abs_of_nonpos hx,
        abs_of_nonpos (sub_nonpos.mpr (hx.trans h))]
      linarith
  have h₁ := (polar_error hx (min_le_right y 0) a b).trans (add_le_add he le_rfl)
  unfold clipped
  split
  · rename_i h
    refine (norm_sub_le_norm_sub_add_norm_sub _ (polar (min y 0) b) _).trans (add_le_add h₁ ?_)
    rw [sub_zero, polar_norm]
    exact (exp_le_exp.mpr ((min_le_left _ _).trans h.le)).trans (exp_decay n)
  · exact le_add_of_le_of_nonneg h₁ (tolerance_pos n).le

def complement (z : ℂ) : ℝ := √(1-‖z‖^2)

theorem endpoint_bound {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    (complement z - complement w)^2 ≤ 2*‖z-w‖ := by
  have hs (a : ℂ) (ha : ‖a‖ ≤ 1) : (complement a)^2 = 1 - ‖a‖^2 :=
    Real.sq_sqrt (by nlinarith [norm_nonneg a])
  have hp (a : ℂ) : 0 ≤ complement a := sqrt_nonneg _
  have h₁ : (complement z - complement w)^2 ≤ |‖z‖^2 - ‖w‖^2| := by
    rcases le_total (complement z) (complement w) with h | h
    · refine le_trans ?_ (le_abs_self _)
      nlinarith [hs z hz, hs w hw, mul_le_mul_of_nonneg_left h (hp z)]
    · refine le_trans ?_ (neg_le_abs _)
      nlinarith [hs z hz, hs w hw, mul_le_mul_of_nonneg_left h (hp w)]
  refine h₁.trans ?_
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (by linarith) (abs_norm_sub_norm_le _ _) (abs_nonneg _) (by norm_num)

theorem flag_precision (n : ℕ) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (he : ‖z-w‖ ≤ tolerance (2*n)) :
    ‖z-w‖^2 + (complement z - complement w)^2 ≤ 3*(tolerance n)^2 := by
  have ht : tolerance (2*n) = (tolerance n)^2 := by
    rw [tolerance, tolerance, Nat.mul_comm, pow_mul, inv_pow]
  have h₁ := endpoint_bound hz hw
  have h₂ := he.trans (tolerance_le_one _)
  rw [ht] at he
  nlinarith [norm_nonneg (z-w)]

end FourierSchur.GridPolar

end
end

-- Discrete Gaussian Error
section

/-! The sampled Gaussian loses only quadratic norm under cell projection.
This estimate uses the actual signed sample vector including its phase. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.DiscreteGaussianError
open MeasureTheory Grid GridGaussian GridOperators GridFourier GaussianDeficit Finset
open scoped Real InnerProductSpace

theorem resample (N : ℕ) [NeZero N] (v : Data ℂ) :
    E N ℂ (ContinuousLinearMap.adjoint (E N ℂ) (E N ℂ v)) = E N ℂ v := by
  let h := spacing N
  have hp : 0 < h := spacing_pos N
  apply PiLp.ext
  intro i
  rw [E_representative _ _ (adjoint_representative N v (Filter.EventuallyEq.rfl)), E_eval]
  have hi : signed i ∈ univ.image (signed (N:=N)) := mem_image_of_mem signed (mem_univ i)
  have he : (∫ x in cell h (signed i), projected N v x) =
      ∫ x in cell h (signed i), Grid.average h v (signed i) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    exact reconstruct_on hp hi hx
  rw [setIntegral_const, show volume.real (cell h (signed i)) = h from interval_volume _ hp,
      Grid.average, smul_inv_smul₀ hp.ne'] at he
  unfold encode
  rw [he]

theorem sampling_pythagoras (N : ℕ) [NeZero N] (v : Data ℂ) :
    ‖ContinuousLinearMap.adjoint (E N ℂ) (E N ℂ v) - v‖^2 =
    ‖v‖^2 - ‖E N ℂ v‖^2 := by
  let z := ContinuousLinearMap.adjoint (E N ℂ) (E N ℂ v)
  have hz : ‖z‖^2 = ‖E N ℂ v‖^2 := by
    have hi : ⟪z,z⟫_ℂ = ⟪E N ℂ v, E N ℂ v⟫_ℂ := by
      unfold z
      rw [ContinuousLinearMap.adjoint_inner_left, resample]
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ),hi,inner_self_eq_norm_sq]
  rw [norm_sub_sq (𝕜:=ℂ), ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
  change ‖z‖^2 - _ + _ = _
  rw [hz]
  ring

def signedState (p : ℕ) := BinaryQFT.encode p (fun j => encode (spacing (2^p)) gaussian (signed j))

theorem signedState_norm_eq (p : ℕ) :
    ‖signedState p‖ = ‖E (2^p) ℂ (gaussian_lp.toLp gaussian)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.norm_sq_eq,
    PiLp.norm_sq_eq_of_L2]
  refine Fintype.sum_equiv (BinaryQFT.label p) _ _ ?_
  intro b
  rw [E_representative _ _ gaussian_lp.coeFn_toLp]
  rfl

theorem signedState_norm (p : ℕ) : ‖signedState p‖ ≤ 1 := by
  let v := gaussian_lp.toLp gaussian
  have hv : ‖v‖^2 = 1 := by
    rw [← lp_energy, energy_ae gaussian_lp.coeFn_toLp]
    exact gaussian_norm_integral
  rw [signedState_norm_eq]
  refine (sample_bound (2^p) v).trans ?_
  nlinarith [norm_nonneg v]

theorem deficit_sq (c : ℕ) (hc : 2 ≤ c) :
    |1 - ‖signedState (2*c)‖| ≤ (3 * spacing (2^(2*c)))^2 := by
  let v := gaussian_lp.toLp gaussian
  have hv : ‖v‖^2 = 1 := by
    rw [← lp_energy, energy_ae gaussian_lp.coeFn_toLp]
    exact gaussian_norm_integral
  have hn : Even ((2:ℕ)^(2*c)) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*c ≠ 0 by omega)
    rw [hk, pow_succ]
    exact even_two.mul_left _
  have hd := (reconstruction_norm _ v gaussian_lp.coeFn_toLp).trans_le (projection_error _ hn)
  have h := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [sampling_pythagoras, hv] at h
  rw [abs_of_nonneg (sub_nonneg.mpr (signedState_norm _)), signedState_norm_eq]
  refine le_trans ?_ h
  apply sub_le_sub_left
  rw [sq]
  exact mul_le_of_le_one_right (norm_nonneg _) ((signedState_norm_eq _).symm.trans_le (signedState_norm _))

theorem twice_tolerance (c : ℕ) :
    2 * tolerance c ≤ spacing (2^(2*c)) := by
  have ht := tolerance_pos c
  rw [← sq_le_sq₀ (by positivity : 0 ≤ 2 * tolerance c) (spacing_pos _).le]
  unfold spacing tolerance
  rw [Real.sq_sqrt (by positivity), mul_pow, inv_pow, ← pow_mul, Nat.mul_comm c 2,
    ← div_eq_mul_inv]
  push_cast
  exact div_le_div_of_nonneg_right (by linarith [Real.two_le_pi]) (by positivity)

end FourierSchur.DiscreteGaussianError

end
end

-- Grid Flag Aux
section

/-! Wiring identities for E.1. The reversible evaluator is used only through
its action on computational basis states with initialized scratch. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.GridFlagAux
open Model Control BitCircuit NandCompiler
open ExactThree (ket_inner)

variable {N n k m a r u q : ℕ}

def turn (e : Layout N n a) : Layout N a n := (Equiv.sumComm _ _).trans e

theorem pack_turn (e : Layout N n a) (x : Bits n) (y : Bits a) :
    pack (turn e) x y = pack e y x := by
  funext i
  obtain ⟨i,rfl⟩ := e.surjective i
  cases i with
  | inl i => exact (pack_right (turn e) x y i).trans (pack_left e y x i).symm
  | inr i => exact (pack_left (turn e) x y i).trans (pack_right e y x i).symm

theorem pack_eq (e : Layout N n a) (y v : Bits a) (x u : Bits n) :
    pack e y x = pack e v u ↔ y = v ∧ x = u := by
  simp [pack]

theorem pack_surj (e : Layout N n a) (b : Bits N) :
    ∃ y x, b = pack e y x :=
  ⟨(splitBits e b).1, (splitBits e b).2, ((splitBits e).symm_apply_apply b).symm⟩

theorem pack_zero (e : Layout N n a) : pack e (zeros a) (zeros n) = zeros N := by
  funext i
  obtain ⟨i,rfl⟩ := e.surjective i
  cases i with
  | inl i => exact pack_left e _ _ _
  | inr i => exact pack_right e _ _ _

theorem code_pair {X I : Type} [Encoding X] [Encoding I] (x : X) (i : I) :
    code (x,i) = pack (flat (width X) (width I)) (code i) (code x) := by
  change Fin.append (code x) (code i) = _
  apply bits_ext
  · intro j
    change Fin.append (code x) (code i) (Fin.castAdd (width I) j) = _
    rw [Fin.append_left]
    exact (pack_left (flat _ _) (code i) (code x) j).symm
  · intro j
    change Fin.append (code x) (code i) (Fin.natAdd (width X) j) = _
    rw [Fin.append_right]
    exact (pack_right (flat _ _) (code i) (code x) j).symm

theorem split_ket (e : Layout N n a) (v t : Bits a) (x : Bits n) :
    split e (ket (pack e v x)) t = if t = v then ket x else 0 := by
  apply PiLp.ext
  intro y
  rw [split_pack]
  by_cases ht : t = v
  · subst t; simp [ket,pack_eq]
  · simp [ht,ket,pack_eq]

theorem multiplex_ket (e : Layout N n a) (t : Bits a) (x y : Bits n)
    (U : Bits a → UnitaryOn n) (h : U t (ket x) = ket y) :
    multiplex e U (ket (pack e t x)) = ket (pack e t y) := by
  apply (split e).injective
  apply PiLp.ext
  intro s
  rw [multiplex_block, split_ket, split_ket]
  by_cases he : s = t
  · simp [he,h]
  · simp [he]

theorem place_ket (e : Layout N n a) (t : Bits a) (x y : Bits n)
    (C : Circuit n) (h : run C (ket x) = ket y) :
    run (place e C) (ket (pack e t x)) = ket (pack e t y) := by
  apply (split e).injective
  apply PiLp.ext
  intro s
  rw [place_run, split_ket, split_ket]
  by_cases he : s = t
  · simp [he,h]
  · simp [he]

theorem ket_conjugate (C : UnitaryOn n) (D : UnitaryOn n)
    (x y x' y' : Bits n) (hx : C (ket x) = ket x') (hy : C (ket y) = ket y') :
    C.symm (D (C (ket x))) y = D (ket x') y' := by
  change C.symm (D (C (ExactThree.ket x))) y = D (ExactThree.ket x') y'
  rw [← ket_inner, ← C.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  change inner ℂ (C (ket y)) (D (C (ket x))) = _
  rw [hx, hy]
  exact ket_inner _ _

/-- The Boolean workspace and the flag workspace are separate. -/
abbrev scratch (m u q : ℕ) := m + (u + q)

def evaluator (e : Layout N n (scratch m u q)) : Layout N (n+m+u) q :=
  promote (promote e (flat m (u+q))) (flat u q)

def flag (e : Layout N n (scratch m u q)) : Layout N (m+q) (u+n) :=
  nest (turn e) (promote (flat m (u+q)) (turn (flat u q)))

def record (e : Layout N n (scratch m u q)) (x : Bits n) (z : Bits m) : Bits N :=
  pack e (pack (flat m (u+q)) (zeros _) z) x

theorem record_eval (e : Layout N n (scratch m u q)) (x : Bits n) (z : Bits m) :
    pack (evaluator e) (zeros q) (join (join x z) (zeros u)) = record e x z := by
  change pack (promote (promote e (flat m (u+q))) (flat u q)) (zeros q)
    (pack (flat (n+m) u) (zeros u) (pack (flat n m) z x)) = _
  rw [pack_promote, pack_promote, pack_zero]
  rfl

theorem record_flag (e : Layout N n (scratch m u q)) (x : Bits n) (z : Bits m) :
    pack (flag e) (join (zeros u) x) (join z (zeros q)) = record e x z := by
  change pack (nest (turn e) (promote (flat m (u+q)) (turn (flat u q))))
    (pack (flat u n) x (zeros u)) (pack (flat m q) (zeros q) z) = _
  rw [pack_nest, pack_turn, pack_promote, pack_zero]
  rfl

theorem compute_entry (e : Layout N n (scratch m u q)) (C : Circuit (n+m+u))
    (x : Bits n) (z : Bits m)
    (h : run C (ket (join (join x (zeros m)) (zeros u))) = ket (join (join x z) (zeros u))) :
    run (place (evaluator e) C) (ket (pack e (zeros _) x)) = ket (record e x z) := by
  have hh := place_ket (evaluator e) (zeros q) _ _ C h
  rw [record_eval, record_eval] at hh
  unfold record at hh ⊢
  rwa [pack_zero] at hh

theorem flag_entry (e : Layout N n (scratch m u q)) (D : Circuit (m+q))
    (x y : Bits n) (z v : Bits m) :
    run (place (flag e) D) (ket (record e x z)) (record e y v) =
      if y = x then run D (ket (join z (zeros q))) (join v (zeros q)) else 0 := by
  rw [← record_flag e x z, ← record_flag e y v, ← split_pack, place_run, split_ket]
  have h : join (zeros u) y = join (zeros u) x ↔ y = x := by simp [join]
  by_cases hy : y = x <;> simp [h, hy]

def bitXor (z : Bits N) : Equiv.Perm (Bits N) where
  toFun x i := x i ^^ z i
  invFun x i := x i ^^ z i
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

def copyOp (w : Fin a ↪ Fin N) (t : Bits a) : UnitaryOn N :=
  quantum (bitXor (Function.extend w t (zeros N)))

theorem copy (w : Fin a ↪ Fin N) :
    ∃ C : Circuit (N+a), C.length ≤ a ∧ run C = multiplex (flat N a) (copyOp w) := by
  let d := left N a ∘ w
  obtain ⟨C,hc,h⟩ := (Bennett.physical_library (N+a)).copy (right N a) d
    ((left_inj _ _).comp w.injective) (fun i j => (separate N a (w j) i).symm)
  refine ⟨C,hc,?_⟩
  suffices ∀ s, run C (ket s) = multiplex (flat N a) (copyOp w) (ket s) by
    apply LinearIsometryEquiv.ext
    intro x
    rw [← expand x]
    simp only [map_sum,map_smul,this]
  intro s
  obtain ⟨t,x,rfl⟩ := pack_surj (flat N a) s
  let z := Function.extend w t (zeros N)
  rw [multiplex_ket _ t x (bitXor z x) (copyOp w) (quantum_ket (bitXor z) x)]
  obtain ⟨y,hy,hval,hf⟩ := h (join x t)
  change run C (ket (join x t)) = ket (join _ _)
  rw [hy]
  apply congrArg ket
  apply bits_ext
  · intro i
    rw [join_left]
    change y _ = (x i ^^ z i)
    by_cases hi : ∃ j, w j = i
    · obtain ⟨j,rfl⟩ := hi
      change y (d j) = _
      rw [hval]
      simp only [d,Function.comp_apply,join_left,join_right,z,w.injective.extend_apply]
    · have hz : z i = false := Function.extend_apply' t (zeros N) i hi
      rw [hz,Bool.xor_false,hf _ (fun j h => hi ⟨j,left_inj _ _ h⟩),join_left]
  · intro i
    rw [hf _ (fun j => separate _ _ (w j) i),join_right,join_right]

def addr (n a r : ℕ) : Fin a ↪ Fin (n+(a+r)) :=
  ⟨right n (a+r) ∘ left a r, (right_inj _ _).comp (left_inj _ _)⟩

theorem copy_input (n a r : ℕ) (x : Bits n) (i : Bits a) :
    copyOp (addr n a r) i (ket (join x (zeros (a+r)))) =
      ket (join x (join i (zeros r))) := by
  rw [copyOp,quantum_ket]
  apply congrArg ket
  let w := addr n a r
  let z := Function.extend w i (zeros (n+(a+r)))
  apply bits_ext
  · intro j
    change (join x (zeros (a+r)) (left n (a+r) j) ^^ z (left n (a+r) j)) = _
    have hz : z (left n (a+r) j) = false :=
      Function.extend_apply' i _ _ (fun ⟨k,hk⟩ => separate n (a+r) j _ hk.symm)
    rw [hz,Bool.xor_false,join_left,join_left]
  · intro j
    change (join x (zeros (a+r)) (right n (a+r) j) ^^ z (right n (a+r) j)) = _
    rw [join_right,join_right]
    change (false ^^ _) = _
    rw [Bool.false_xor]
    obtain ⟨j, rfl⟩ := (flat a r).surjective j
    cases j with
    | inl j =>
      exact (w.injective.extend_apply i (zeros _) j).trans (join_left i (zeros r) j).symm
    | inr j =>
      have h : ¬ ∃ k, w k = right n (a+r) (right a r j) := by
        rintro ⟨k,hk⟩
        exact separate a r k j (right_inj _ _ hk)
      exact (Function.extend_apply' i (zeros _) _ h).trans (join_right i (zeros r) j).symm

section Count
open BinaryQFT (number number_cons number_lt)
theorem number_bit {b : ℕ} (x : Bits b) (i : Fin b) :
    (number x).testBit i.val = x i := by
  induction b with
  | zero => exact Fin.elim0 i
  | succ b ih =>
    rw [number_cons]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.val_zero,Nat.testBit_zero]
      cases hx : x 0 <;> simp [Nat.add_mod]
    | succ j =>
      rw [Fin.val_succ,Nat.testBit_succ]
      have he : ∀ (n : ℕ) (q : Bool), (2*n + q.toNat) / 2 = n := by
        intro n q
        cases q <;> simp; omega
      rw [he]
      exact ih _ _

def bitvec (b : ℕ) : Bits b ≃ BitVec b where
  toFun x := BitVec.ofNat b (number x)
  invFun := code
  left_inv x := by
    funext i
    change (BitVec.ofNat b (number x)).toNat.testBit i.val = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (number_lt x),number_bit]
  right_inv x := by
    apply Encoding.inj
    funext i
    change (BitVec.ofNat b (number (code x : Bits b))).toNat.testBit i.val = code x i
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (number_lt (p:=b) (code x))]
    exact number_bit (b:=b) (code x) i

theorem bitvec_code {b : ℕ} (x : BitVec b) : bitvec b (code x) = x :=
  (bitvec b).apply_symm_apply x

theorem code_bitvec {b : ℕ} (x : Bits b) : code (bitvec b x) = x :=
  (bitvec b).symm_apply_apply x

theorem bitvec_toNat {b : ℕ} (x : Bits b) : (bitvec b x).toNat = number x := by
  change (BitVec.ofNat b (number x)).toNat = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (number_lt x)]

end Count

open MPSControl
variable {b : ℕ}

theorem code_pack {X I : Type} [Encoding X] [Encoding I] (x : X) (i : I) :
    code (x,i) = pack (flat (width X) (width I)) (code i) (code x) :=
  code_pair x i

theorem set_bits (s : Finset (Fin a)) :
    ∃ c : Circuit a, c.length ≤ s.card ∧
      run c (ket (zeros a)) = ket (fun i => decide (i ∈ s)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], le_rfl, by simp; rfl⟩
  | @insert i s hi ih =>
    obtain ⟨c,hc,he⟩ := ih
    obtain ⟨d,hd,hf⟩ := (Bennett.physical_library a).x i
    refine ⟨c ++ d, by rw [List.length_append,Finset.card_insert_of_notMem hi]; omega, ?_⟩
    rw [run_append,he,hf]
    apply congrArg ket
    funext j
    by_cases h : j = i
    · simp [h,hi]
    · simp [h]

theorem set_bits_all (v : Bits a) :
    ∃ c : Circuit a, c.length ≤ a ∧ run c (ket (zeros a)) = ket v := by
  obtain ⟨c,hc,he⟩ := set_bits (Finset.univ.filter (fun i => v i = true))
  refine ⟨c,hc.trans ((Finset.card_filter_le _ _).trans_eq (by simp)),?_⟩
  simpa using he

def layout (m b a : ℕ) : Layout (m+(b+a)) (a+b) m :=
  ((Equiv.sumCongr ((flat a b).symm.trans (turn (flat b a))) (Equiv.refl (Fin m)))).trans
    (turn (flat m (b+a)))

theorem layout_pack (x : Bits m) (i : Bits b) (z : Bits a) :
    pack (layout m b a) x (join z i) = join x (join i z) := by
  apply bits_ext
  · intro k
    exact (pack_right (layout m b a) x _ k).trans (join_left x _ k).symm
  · intro k
    rw [join_right]
    obtain ⟨k,rfl⟩ := (flat b a).surjective k
    cases k with
    | inl k =>
      have h : right m (b+a) (flat b a (.inl k)) =
          layout m b a (.inl (right a b k)) := by simp [layout,turn,right,flat]
      rw [h,pack_left,join_right]
      exact (join_left i z k).symm
    | inr k =>
      have h : right m (b+a) (flat b a (.inr k)) =
          layout m b a (.inl (left a b k)) := by simp [layout,turn,left,right,flat]
      rw [h,pack_left,join_left]
      exact (join_right i z k).symm

theorem lookup (m : ℕ) (f : Bits b → Bits a) :
    ∃ C : Circuit (m+(b+a)), C.length ≤ 2^b * (18*(b+2)^4*a) ∧
      ∀ (x : Bits m) (i : Bits b), run C (ket (join x (join i (zeros a)))) =
        ket (join x (join i (f i))) := by
  choose c hc he using fun i => set_bits_all (f i)
  obtain ⟨d,hd,hu⟩ := MultiplexLinear.compile c hc
  refine ⟨place (layout m b a) d, by rw [place_length]; exact hd,?_⟩
  intro x i
  rw [← layout_pack, ← layout_pack x i (f i)]
  apply place_ket
  rw [hu]
  exact multiplex_ket (flat a b) i _ _ _ (he i)

def branch (i : Bits a) : Space m →ₗ[ℂ] Space (m+a) where
  toFun v := (split (flat m a)).symm (PiLp.single 2 i v)
  map_add' x y := by rw [PiLp.single_add, map_add]
  map_smul' c x := by
    rw [RingHom.id_apply,← map_smul]
    apply congrArg
    apply PiLp.ext
    intro j
    by_cases h : j = i <;> simp [h]

theorem branch_at (i j : Bits a) (v : Space m) :
    split (flat m a) (branch i v) j = if j = i then v else 0 := by
  change split _ ((split _).symm (PiLp.single 2 i v)) j = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  by_cases h : j = i <;> simp [h]

theorem branch_ket (i : Bits a) (x : Bits m) :
    branch i (ket x) = ket (join x i) := by
  apply (split (flat m a)).injective
  apply PiLp.ext
  intro j
  rw [branch_at]
  exact (split_ket _ _ _ _).symm

theorem branch_action (R : Bits a → UnitaryOn m) (i : Bits a) (v : Space m) :
    multiplex (flat m a) R (branch i v) = branch i (R i v) := by
  apply (split (flat m a)).injective
  apply PiLp.ext
  intro j
  rw [multiplex_block,branch_at,branch_at]
  by_cases h : j = i <;> simp [h]

theorem loaded_clean (v : Bits (b+a) → Space m) (α : Space b) :
    loaded v (clean b a α) =
      ∑ i : Bits b, α i • branch (join i (zeros a)) (v (join i (zeros a))) := by
  apply (split (flat m (b+a))).injective
  apply PiLp.ext
  intro s
  obtain ⟨t,i,rfl⟩ := pack_surj (flat b a) s
  rw [loaded_at]
  have h : (clean b a α) (pack (flat b a) t i) = if t = zeros a then α i else 0 := by
    rw [← split_pack]
    change split finSumFinEquiv (clean b a α) t i = _
    rw [clean_block]
    unfold zeros
    split <;> rfl
  rw [h,map_sum,WithLp.ofLp_sum,Finset.sum_apply]
  simp only [map_smul,PiLp.smul_apply,branch_at]
  by_cases ht : t = zeros a
  · subst t
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl,if_pos (show pack (flat b a) (zeros a) i = join i (zeros a) from rfl)]
      rfl
    · intro j _ hj
      have hn : pack (flat b a) (zeros a) i ≠ join j (zeros a) :=
        fun he => hj ((pack_eq _ _ _ _ _).mp he).2.symm
      rw [if_neg hn,smul_zero]
    · simp
  · rw [if_neg ht,zero_smul]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hn : pack (flat b a) t i ≠ join j (zeros a) :=
      fun he => ht ((pack_eq _ _ _ _ _).mp he).1
    rw [if_neg hn,smul_zero]

theorem wrap (f : Bits b → Bits a) (R : Bits (b+a) → UnitaryOn m)
    (c : Circuit (m+(b+a))) (h : run c = multiplex (flat m (b+a)) R) :
    ∃ c' : Circuit (m+(b+a)), c'.length ≤ c.length + 2 * (2^b * (18*(b+2)^4*a)) ∧
      ∀ α : Space b, run c' (start m (clean b a α)) =
        loaded (fun t => R (pack (flat b a) (f ((splitBits (flat b a) t).2))
          ((splitBits (flat b a) t).2)) (ket (zeros m))) (clean b a α) := by
  obtain ⟨D,hd,he⟩ := lookup m f
  have hb (i : Bits b) (v : Space m) :
      run D (branch (join i (zeros a)) v) = branch (join i (f i)) v := by
    rw [← expand v]
    simp only [map_sum,map_smul,branch_ket,he]
  refine ⟨D ++ c ++ dagger D, by rw [List.length_append,List.length_append,dagger_cost]; omega,?_⟩
  intro α
  rw [start,loaded_clean,loaded_clean,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,run_append,run_append,h,hb,branch_action,run_dagger,← hb,
    LinearIsometryEquiv.symm_apply_apply]
  have hi : (splitBits (flat b a) (join i (zeros a))).2 = i :=
    congrArg (fun v : Σ _ : Bits a, Bits b => v.2)
      ((splitBits (flat b a)).apply_symm_apply ⟨zeros a,i⟩)
  rw [hi]
  rfl

end FourierSchur.GridFlagAux

end
end

-- Occupation Preparation
section

/-! # Appendix E.1. Coherent occupation-state preparation

The final estimate holds in the norm of the physical register for all
control amplitudes. The gate count is polynomial in κ and J. For fixed
polynomial cutoffs on J the dependence is bounded by J times a polynomial
in κ. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Real
namespace FourierSchur.OccupationPreparation
open FourierSchur.Model FourierSchur.MPSCoordinates FourierSchur.MPSControl
open FourierSchur.Grid FourierSchur.GridGaussian FourierSchur.GridWindow
open FourierSchur.GaussianPreparation
open FourierSchur.ExactThree (ket zeroBits)

def step (κ : ℕ) := spacing (2^(2*κ))

def family (κ a : ℕ) (i : Bits a) := occupationState κ (BinaryQFT.number i)

def Fits (κ J : ℕ) : Prop := κ * (J:ℝ) + step κ ≤ π / step κ

theorem positive_step (κ : ℕ) : 0 < step κ := spacing_pos _

theorem deficit (κ u : ℕ) (hκ : 2 ≤ κ) :
    |1 - ‖occupationState κ u‖| ≤ 40 * step κ ^ 2 * ((u:ℝ)+1) := by
  let N := 2^(2*κ)
  let m := N/2
  have hN : Even N := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*κ ≠ 0 by omega)
    unfold N
    rw [ht]
    exact ⟨2^t,by rw [pow_succ]; omega⟩
  have h := GridDeficit.plane_deficit m u (spacing_pos N) (spacing_radius hN)
  have he : 2*m = N := by
    obtain ⟨k,hk⟩ := hN
    unfold m
    omega
  rw [he] at h
  rw [← Real.sqrt_sq (norm_nonneg (occupationState κ u)),occupationState,plane_norm_sq]
  exact h

theorem prepare (κ u : ℕ) (hκ : 2 ≤ κ) :
    ∃ c : Circuit (2*κ+2*κ), c.length ≤ occupationCost κ u ∧
      ‖run c (ket (zeroBits (2*κ+2*κ))) - occupationState κ u‖ ≤
        2 * step κ + 40 * step κ ^ 2 * ((u:ℝ)+1) := by
  obtain ⟨c,hc,he⟩ := occupation_circuit κ u hκ
  exact ⟨c,hc,he.trans (add_le_add (mul_le_mul_of_nonneg_left
    (GaussianDeficit.spacing_parameters κ hκ).1 (by norm_num)) (deficit κ u hκ))⟩

theorem cost_mono (κ : ℕ) : Monotone (occupationCost κ) := by
  intro x y h
  apply MPS.planeCost_mono
  gcongr

theorem coherent (κ a : ℕ) (hκ : 2 ≤ κ) :
    ∃ c : Circuit (2*κ+2*κ+a), c.length ≤ 2^a * (18*(a+2)^4*occupationCost κ (2^a)) ∧
      ∀ α : Space a,
        ‖run c (start (2*κ+2*κ) α) - loaded (family κ a) α‖ ≤
          (2*step κ + 40*step κ^2*(2:ℝ)^a) * ‖α‖ := by
  have hs := positive_step κ
  apply controlled _ (by positivity)
  intro i
  obtain ⟨c,hc,he⟩ := prepare κ (BinaryQFT.number i) hκ
  have hi := BinaryQFT.number_lt i
  refine ⟨c,hc.trans (cost_mono κ hi.le),he.trans (add_le_add le_rfl ?_)⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_of_lt hi) (by positivity)

theorem scale_bound (κ a : ℕ) (hκ : 2 ≤ κ) (hfit : Fits κ (2^a)) :
    step κ * (2:ℝ)^a ≤ 2 ∧ a ≤ κ+1 := by
  have hs := positive_step κ
  unfold Fits at hfit
  push_cast at hfit
  have h₁ := (le_div_iff₀ hs).mp hfit
  have h₂ : (2:ℝ) ≤ κ := by exact_mod_cast hκ
  have hu : step κ * (2:ℝ)^a ≤ 2 := by
    linarith [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ step κ * 2^a by positivity),
      sq_nonneg (step κ),Real.pi_le_four]
  refine ⟨hu,?_⟩
  have ht : ((2:ℝ)^κ)⁻¹ ≤ step κ := (GaussianDeficit.spacing_parameters κ hκ).1
  have hj := (mul_le_mul_of_nonneg_right ht (show 0 ≤ (2:ℝ)^a by positivity)).trans hu
  rw [inv_mul_le_iff₀ (by positivity),← pow_succ] at hj
  exact (pow_le_pow_iff_right₀ (show (1:ℝ) < 2 by norm_num)).mp hj

/-- On the stated grid the control register is logarithmic in the grid
size and the preparation error is bounded independently of J. -/
theorem dyadic (κ a : ℕ) (hκ : 2 ≤ κ) (hfit : Fits κ (2^a)) :
    ∃ c : Circuit (2*κ+2*κ+a), c.length ≤ 2^a * (18*(κ+3)^4*occupationCost κ (2^a)) ∧
      ∀ α : Space a,
        ‖run c (start (2*κ+2*κ) α) - loaded (family κ a) α‖ ≤ 82*step κ*‖α‖ := by
  obtain ⟨c,hc,he⟩ := coherent κ a hκ
  obtain ⟨h₁,h₂⟩ := scale_bound κ a hκ hfit
  refine ⟨c,hc.trans ?_,?_⟩
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  intro α
  refine (he α).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  linarith [mul_le_mul_of_nonneg_left h₁ (positive_step κ).le]

theorem polynomial_cutoff (κ a r : ℕ) (hκ : 2 ≤ κ) (hfit : Fits κ (2^a)) (hJ : 2^a ≤ κ^r) :
    ∃ c : Circuit (2*κ+2*κ+a), c.length ≤ 2^a * (18*(κ+3)^4*occupationCost κ (κ^r)) ∧
      ∀ α : Space a,
        ‖run c (start (2*κ+2*κ) α) - loaded (family κ a) α‖ ≤ 82*step κ*‖α‖ := by
  obtain ⟨c,hc,he⟩ := dyadic κ a hκ hfit
  exact ⟨c,hc.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cost_mono κ hJ))),he⟩

end FourierSchur.OccupationPreparation

end
end

-- Duhamel Rates
section

/-! # Lemma G.4 for the two ideal evolutions

The amplitude exponent is fixed after b (word charge and generator budget),
m (moment loss per letter) and d (formal radius exponent). The target rate A
only enters the threshold on L.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelRates

open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelPower
open FourierSchur.DuhamelRemainder FourierSchur.FreeWords FourierSchur.DuhamelQuartic
open FourierSchur.DuhamelTangent FourierSchur.DuhamelComparison FourierSchur.DuhamelEndpoint
open FourierSchur.DuhamelBudget FourierSchur.DuhamelLinear Set

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Y : ι → End E} (F : Flow Y) {L : ℕ} {s Z A : ℝ}

section
open Finset
variable {X : ι → End E} {G : Flow X} {N : ℕ} {τ W M K ρ r : ℝ}

/-- The constant degree-four branch. The ideal path is parameterized
by physical time, and the amplitude enters as its fourth power. -/
theorem quartic_transfer_local (hL : 4 ≤ L) (hW : 0 ≤ W) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hρ : 0 < ρ) (hm : M ≤ K*ρ) (hs : |s| * K ≤ r) (hr : r*L ≤ 1)
    (hz : 2*W*(20+1) ≤ Real.exp (Z*L)) (hA : r ≤ Real.exp (-A-Z))
    (w : Word ι) (hw : w.length ≤ N) (hc : charge id w * M ≤ K)
    (ht : |s| * charge id w ≤ τ)
    (P : LieForm ι 4) (hb : 4 * ρ^4 * mass (P.value letter) ≤ 1/3)
    (he : weight L ρ (series w - ideal (P.value letter)) ≤ 1/4)
    (hmass : weight L ρ (series w - ideal (P.value letter)) ≤ r^L)
    (y : ℝ → E)
    (hy : ∀ u, |u| ≤ |s| → HasDerivAt y (P.value X (y (u^4))) (u^4))
    (h : ∀ u, |u| ≤ |s| → Moment G L N τ W M u (y (u^4))) :
    ‖evolve G w s (y 0) - y (s^4)‖ ≤ Real.exp (-A*L) := by
  let f := fun u : ℝ => y (u^4)
  have ht' (u : ℝ) (hu : |u| ≤ |s|) :
      HasDerivAt f ((∑ n ∈ range L, u^n • term (P.value X) n (f u)) + 0) u := by
    rw [derivative_sum hL, add_zero]
    simpa [f, Function.comp_def] using! (hy u hu).scomp (h := fun t : ℝ => t^4) u ((hasDerivAt_id' u).pow 4)
  have h0 : f 0 = y 0 := by simp [f]
  rw [← h0]
  exact formal_transfer (by omega) hW hM hK hρ hm hs hr hz hA w hw hc ht
    (ideal (P.value letter)) (radialY (P.value letter)) (ideal_constant _)
    (weight_ideal hL hρ.le _ hb) (ideal_degree _) he hmass f (fun _ => 0)
    (term (P.value X)) (fun n _ => radial_realizes P X n) ht'
    (fun _ _ => by rw [norm_zero]; positivity) h

end

theorem lemma_G_4_quartic (b m d : ℕ) (hl : 4 ≤ L)
    (ha : Real.exp (A+(Z+11)) ≤ L)
    (hs : |s| ≤ ((L:ℝ)^(b+d+3+m+2))⁻¹)
    (w : Word ι) (hw : w.length ≤ L^b) (hc : charge id w ≤ (L:ℝ)^b)
    (P : LieForm ι 4) (hP : mass (P.value letter) ≤ (L:ℝ)^b)
    (he : weight L ((L:ℝ)^d)⁻¹ (series w - ideal (P.value letter)) ≤ ((L:ℝ)^(2*L))⁻¹)
    (y : ℝ → E) (hy : ∀ u, |u| ≤ |s| → HasDerivAt y (P.value Y (y (u^4))) (u^4))
    (h : ∀ u, |u| ≤ |s| → Moment F L (L^b) ((L:ℝ)^m)⁻¹
      (Real.exp (Z*L)) ((L:ℝ)^m) u (y (u^4))) :
    ‖evolve F w s (y 0) - y (s^4)‖ ≤ Real.exp (-A*L) := by
  obtain ⟨H,hρ,hτ⟩ := budgets b m d hl ha hs
  have hh := ((weight_mono L _ H.ρ₀.le hρ).trans he).trans H.herr
  have hh' := hh.trans (half_le_self (pow_nonneg H.r₀.le L))
  exact quartic_transfer_local hl H.w₀ H.m₀ H.k₀ H.ρ₀ H.hm H.hs H.hr H.hz H.ha w hw
    ((mul_le_mul_of_nonneg_right (hc.trans (le_add_of_nonneg_right
      (by norm_num : (0:ℝ)≤3))) H.m₀).trans H.hc)
    ((mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans hτ) P
    ((mul_le_mul_of_nonneg_left hP (by positivity)).trans H.hb)
    (hh'.trans H.hrL) hh' y hy h

/-- The ideal ODE in the actual truncated free word algebra, at unit
amplitude. For differentiability we use the norm of the smaller radius. -/
def FormalSolution {ρ : ℝ} (hρ : 0 < ρ) (w : ℝ → Word ι) (f : ℝ → Jet ι L) : Prop :=
  letI := jetNormedRing ι L hρ
  letI := jetNormedAlgebra ι L hρ
  f 0 = 1 ∧ ContinuousOn f (Icc 0 1) ∧
    ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt f (cut L (linear generator (w t)) * f t) t

theorem lemma_G_4_linear (b m d : ℕ) (hl : 4 ≤ L)
    (ha : Real.exp (A+(Z+11)) ≤ L)
    (hs : |s| ≤ ((L:ℝ)^(b+d+3+m+2))⁻¹)
    (a : Word ι) (hc : charge id a ≤ (L:ℝ)^b)
    (w : ℝ → Word ι) (hw : ∀ t ∈ Ico (0:ℝ) 1, charge id (w t) ≤ (L:ℝ)^b)
    (y : ℝ → E) (cy : ContinuousOn y (Icc 0 1))
    (hy : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt y (s • linear Y (w t) (y t)) t)
    (f : ℝ → Jet ι L) (hf : FormalSolution (show 0 < ((L:ℝ)^(b+d+3))⁻¹ by
      have : 0 < L := by omega
      positivity) w f)
    (he : jetMass ((L:ℝ)^d)⁻¹ (cut L (series a) - f 1) ≤ ((L:ℝ)^(2*L))⁻¹)
    (hv : ‖y 0‖ = 1) (h : Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m)) :
    ‖evolve F a s (y 0) - y 1‖ ≤ Real.exp (-A*L) := by
  obtain ⟨H,hρ,_⟩ := budgets b m d hl ha hs
  let _ := jetNormedRing ι L H.ρ₀
  let _ := jetNormedAlgebra ι L H.ρ₀
  let _ := jetNormOne ι L H.ρ₀
  obtain ⟨h₀,cf,hf'⟩ := hf
  have hj : ∀ p : Jet ι L, ‖p‖ ≤ jetMass ((L:ℝ)^d)⁻¹ p := by
    intro p
    obtain ⟨q,rfl⟩ := cut_surjective L p
    exact weight_mono L q H.ρ₀.le hρ
  exact linear_transfer (cut L) F (by omega) H.w₀ H.m₀ H.k₀ H.ρ₀ H.hm H.hs H.hr H.hz H.ha a
    ((mul_le_mul_of_nonneg_right (hc.trans (le_add_of_nonneg_right
      (by norm_num : (0:ℝ)≤3))) H.m₀).trans H.hc)
    (fun _ => rfl) w H.b₀ hw H.hc H.hσ y f h₀ cy cf hy hf' H.r₀ H.hrL
    (((hj _).trans he).trans H.herr) hv h

end FourierSchur.DuhamelRates

end
end

-- Free Words Accuracy
section

/-!
# Appendix G. Accuracy of Algorithm G.1 in the weighted free word norm

This is the reduction from the pointwise endpoint Taylor estimates to
the exact formal-accuracy hypothesis in Lemma G.4. The schedule is implemented
in `Pulse.pulseWord`.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

open PowerSeries Pulse DuhamelPower

variable {ι : Type*} {L N D B c : ℕ} {ρ z ν M K C₀ : ℝ}

/-- Cancellation of the common evolution over the negative time interval. -/
theorem cancel_negative {a b : PowerSeries (Jet ι L)} (U : Series ι)
    (hb : AllOrder 1 (1-b)) (h : constantCoeff a = cut L U * constantCoeff b) :
    constantCoeff (a*geometric L b) = cut L U := by
  rw [map_mul, h, mul_assoc, ← map_mul, (geometric_inverse _ hb.nilpotent).2, map_one, mul_one]

/-- The algorithm's actual pulse series, in chronological order for G.4. -/
theorem formal_accuracy {k : ℕ} (hρ : 0 < ρ) (hL : 4 ≤ L)
    (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hK : 0 ≤ K) (hC : 0 ≤ C₀) (hz : 0 < z) (hz' : z ≤ 1) (hzρ : z ≤ ρ)
    (hM : 0 ≤ M) (hs : ρ*M ≤ 1/8) {a b : PowerSeries (Jet ι L)}
    (h₁ : Bounded N a) (h₀ : Bounded N b)
    (hA : ∀ j ≤ N, Majorized M j (coeff j (1-a)))
    (hB : ∀ j ≤ N, Majorized M j (coeff j (1-b)))
    (S : Seed ι) (E₁ E₀ : ℕ → ℕ → Jet ι L)
    (hl₁ : GridLocal hρ N k z ν K C₀ a (table S L k ν z 1) E₁)
    (hl₀ : GridLocal hρ N k z ν K C₀ b (table S L k ν z 0) E₀)
    (U : Series ι) (hU : constantCoeff a = cut L U * constantCoeff b)
    (hsmall : 16 * localError L K C₀ z ≤ 1/6) :
    weight L ρ (series (pulseWord S L k ν z).reverse - U) ≤
      extrapolationError L ρ z (16 * localError L K C₀ z) := by
  have hb := (endpoint_majorant hM hρ.le hρ.le hs (by linarith) h₀ hB).1
  rw [← jetMass_cut, map_sub, pulseWord_series, ← cancel_negative U hb hU]
  exact grid_product_bound hρ hL hk hν hK hC hz hz' hzρ hM hs h₁ h₀ hA hB
    _ _ E₁ E₀ hl₁ hl₀ hsmall

/-- The threshold L^(-2L) of Lemma G.4. No bound on an assembled grid
or its inverse is an input. The local translation constant may be as
large as L^(cL)/(4 exp(4K)). -/
theorem formal_threshold {k : ℕ} (hL : 4 ≤ L) (hD : D+5 ≤ B) (hc : c+13 ≤ B)
    (hρ : 0 < ((L : ℝ)^D)⁻¹)
    (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hK : 0 ≤ K) (hC : 0 ≤ C₀) (hm : 4*Real.exp (4*K)*C₀ ≤ (L : ℝ)^(c*L))
    (hM : 0 ≤ M) (hs : ((L : ℝ)^D)⁻¹*M ≤ 1/8) {a b : PowerSeries (Jet ι L)}
    (h₁ : Bounded N a) (h₀ : Bounded N b)
    (hA : ∀ j ≤ N, Majorized M j (coeff j (1-a)))
    (hB : ∀ j ≤ N, Majorized M j (coeff j (1-b)))
    (S : Seed ι) (E₁ E₀ : ℕ → ℕ → Jet ι L)
    (hl₁ : GridLocal hρ N k ((L : ℝ)^B)⁻¹ ν K C₀ a (table S L k ν ((L : ℝ)^B)⁻¹ 1) E₁)
    (hl₀ : GridLocal hρ N k ((L : ℝ)^B)⁻¹ ν K C₀ b (table S L k ν ((L : ℝ)^B)⁻¹ 0) E₀)
    (U : Series ι) (hU : constantCoeff a = cut L U * constantCoeff b) :
    weight L ((L : ℝ)^D)⁻¹ (series (pulseWord S L k ν ((L : ℝ)^B)⁻¹).reverse - U) ≤
      ((L : ℝ)^(2*L))⁻¹ := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hh : 0 < (L : ℝ) := by linarith
  have hz : 0 < ((L : ℝ)^B)⁻¹ := by positivity
  have hz' : ((L : ℝ)^B)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hl)
  have hzρ : ((L : ℝ)^B)⁻¹ ≤ ((L : ℝ)^D)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ hl (by omega))
  obtain ⟨hsmall, herr⟩ := rate hL hD hc hC hm
  exact (formal_accuracy hρ hL hk hν hK hC hz hz' hzρ hM hs h₁ h₀ hA hB
    S E₁ E₀ hl₁ hl₀ U hU hsmall).trans herr

end FourierSchur.FreeWords

end
end

-- Grid Seed Lead
section

/-! # G.3. Exact first term of a compiled group commutator

The formal variable records word length. No generators or coefficients
commute with one another. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSeed
open Pulse FreeWords DuhamelSeries DuhamelPower DuhamelJet PowerSeries

variable {ι R : Type*} [Ring R] {n m : ℕ}

/-- A series starting with one and a designated homogeneous term. -/
def Lead (p : PowerSeries R) (n : ℕ) (a : R) : Prop :=
  constantCoeff p = 1 ∧ ∃ f, p-1 = X^n*f ∧ constantCoeff f = a

theorem lead_one (n : ℕ) : Lead (1 : PowerSeries R) n 0 :=
  ⟨map_one _,0,by simp,map_zero _⟩

theorem Lead.early {p : PowerSeries R} {a : R} (h : Lead p n a) (hm : m < n) :
    coeff m (p-1) = 0 := by
  obtain ⟨_,f,hf,_⟩ := h
  rw [hf,coeff_X_pow_mul',if_neg (not_le.mpr hm)]

theorem Lead.term {p : PowerSeries R} {a : R} (h : Lead p n a) (hn : 0 < n) :
    coeff n p = a := by
  obtain ⟨_,f,hf,ha⟩ := h
  have hh := congrArg (coeff n) hf
  rw [map_sub,coeff_one,if_neg (ne_of_gt hn),sub_zero,coeff_X_pow_mul',
    if_pos le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,ha] at hh
  exact hh

theorem Lead.mul {p q : PowerSeries R} {a b : R} (h : Lead p n a) (g : Lead q n b) :
    Lead (p*q) n (a+b) := by
  obtain ⟨hp,f,hf,ha⟩ := h
  obtain ⟨hq,u,hu,hb⟩ := g
  refine ⟨by rw [map_mul,hp,hq,one_mul], f*q+u, ?_, ?_⟩
  · rw [show p*q-1 = (p-1)*q+(q-1) by noncomm_ring, hf,hu,mul_add,mul_assoc]
  · rw [map_add,map_mul,ha,hb,hq,mul_one]

theorem inv_head (p : (PowerSeries R)ˣ) (h : constantCoeff (p : PowerSeries R) = 1) :
    constantCoeff (p⁻¹ : (PowerSeries R)ˣ).val = 1 := by
  have hh := congrArg (constantCoeff (R := R)) p.val_inv
  rw [map_mul,h,one_mul,map_one] at hh
  exact hh

theorem Lead.comm (p q : (PowerSeries R)ˣ) {a b : R}
    (h : Lead (p : PowerSeries R) n a) (g : Lead (q : PowerSeries R) m b) :
    Lead (↑p * ↑q * ↑p⁻¹ * ↑q⁻¹ : PowerSeries R) (n+m) (a*b-b*a) := by
  obtain ⟨hp,f,hf,ha⟩ := h
  obtain ⟨hq,u,hu,hb⟩ := g
  have hi := inv_head p hp
  have hj := inv_head q hq
  refine ⟨by simp only [map_mul,hp,hq,hi,hj,one_mul],
    (f*u-u*f)*↑p⁻¹*↑q⁻¹, ?_, by simp only [map_mul,map_sub,ha,hb,hi,hj,mul_one]⟩
  have hs (n m : ℕ) (f u : PowerSeries R) :
      (X^n*f)*(X^m*u) = X^(n+m)*(f*u) := by
    rw [pow_add,mul_assoc,← mul_assoc f,← X_pow_mul]
    simp only [mul_assoc]
  rw [bracket_seed,hf,hu,hs,hs,Nat.add_comm m n,← mul_sub]
  simp only [mul_assoc]

def unit (i : ι) (b : ℝ) : (Series ι)ˣ where
  val := pulseSeries i b
  inv := pulseSeries i (-b)
  val_inv := pulse_inverse _ _
  inv_val := by simpa only [neg_neg] using pulse_inverse i (-b)

theorem unit_neg (i : ι) (b : ℝ) : unit i (-b) = (unit i b)⁻¹ := Units.ext rfl

theorem unit_one (i : ι) (b : ℝ) : Lead (unit i b : Series ι) 1 ((b:ℂ) • letter i) := by
  change Lead (pulseSeries i b) _ _
  have hc : constantCoeff (pulseSeries i b) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,pulseSeries,coeff_mk]
    simp [factor]
  refine ⟨hc, PowerSeries.mk fun n => coeff (n+1) (pulseSeries i b),?_,?_⟩
  · have he := eq_shift_mul_X_add_const (pulseSeries i b)
    rw [hc,map_one,← X_mul] at he
    rw [pow_one]
    exact sub_eq_iff_eq_add.mpr he
  · rw [← coeff_zero_eq_constantCoeff_apply,coeff_mk,pulseSeries,coeff_mk]
    simp [factor]

theorem run_series (v : Word ι) :
    (↑(run unit v) : Series ι) = series v.reverse := by
  induction v with
  | nil => simp [run,series]
  | cons p v ih =>
    obtain ⟨i,b⟩ := p
    rw [List.reverse_cons,series_last,← ih]
    simp [run,unit]

end FourierSchur.GridSeed

end
end

-- Finite Shears
section

/-! # Appendix E.3, finite modular implementation and uniform approximation

The permutation acts on all codes. Its pullback uses the inverse
substitutions in reverse order. Array coordinates are (column, letter).
The finite L² error estimate allows any finite superposition in the
total-degree cutoff on both arrays and therefore includes a vacuum
second register.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.FiniteShears

open Matrix Finset ShearGradient ShearTranslation ShearCells ModularShear ThreeModular
open ShearDisplacement
open scoped Matrix.Norms.L2Operator Real

variable {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]

abbrev Signals (I : Type*) := (I × I) ⊕ (I × I)

theorem conjugate_norm (D : Matrix I I ℂ) : ‖D.map star‖ ≤ ‖D‖ := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖Matrix.toEuclideanLin (D.map star) v‖ ≤ _
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
  let z : I → ℂ := fun i => v i
  change ∑ i, ‖((D.map star) *ᵥ z) i‖ ^ 2 ≤ _
  have h : D.map star *ᵥ z = star (D *ᵥ star z) := by
    rw [star_mulVec, star_star, ← mulVec_transpose, conjTranspose_transpose]
  rw [h]
  simpa only [Pi.star_apply, norm_star] using square_sum D (star z)

theorem conjugate_error (A U : Matrix I I ℂ) :
    ‖-(A.map star) - -(U.map star)‖ ≤ ‖A - U‖ := by
  have h : (A-U).map star = A.map star - U.map star := by ext; simp
  rw [neg_sub_neg, norm_sub_rev, ← h]
  exact conjugate_norm _

theorem transpose_error (A U : Matrix I I ℂ) : ‖Aᵀ - Uᵀ‖ ≤ ‖A - U‖ := by
  rw [← transpose_sub, ← Matrix.l2_opNorm_conjTranspose, transpose_conjTranspose]
  exact conjugate_norm _

theorem neg_conjugate_unitary {U : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ) :
    -(U.map star) ∈ unitaryGroup I ℂ := by
  let V := U.map star
  change (-V)ᴴ * (-V) = 1 ∧ (-V) * (-V)ᴴ = 1
  rw [conjTranspose_neg, neg_mul_neg, neg_mul_neg]
  exact Matrix.map_star_mem_unitaryGroup_iff.mpr hu

def rows (U : Matrix I I ℂ) : ThreeModular.Map (I × I) where
  toFun z ri := (U *ᵥ (fun j => z (ri.1,j))) ri.2
  map_add' z w := by
    funext ri
    exact congrFun (mulVec_add U (fun j => z (ri.1,j)) (fun j => w (ri.1,j))) ri.2
  map_smul' c z := by
    funext ri
    exact congrFun (mulVec_smul U c (fun j => z (ri.1,j))) ri.2

theorem rows_unitary {U : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ) (z : I × I → ℂ) :
    size (rows U z) = size z := by
  rw [size, size, Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact sum_congr rfl fun r _ => Shears.unitary_norm_sq hu (fun j => z (r,j))

theorem inverse_rows {U : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ) (p : Pair (I × I)) :
    chain (rows (-(U.map star))) (rows Uᵀ) (join p) =
      join (rows Uᵀ p.1, -(rows (U.map star) p.2)) := by
  obtain ⟨h₁,h₂⟩ := Shears.transpose_pair hu
  let A := rows (-(U.map star))
  let B := rows Uᵀ
  have ha (z : I × I → ℂ) : B (A z) = -z := by
    funext ri
    let v := fun j => z (ri.1,j)
    change (Uᵀ *ᵥ (-(U.map star) *ᵥ v)) ri.2 = -v ri.2
    rw [neg_mulVec, mulVec_neg, mulVec_mulVec, h₁, one_mulVec]
    rfl
  have hb (z : I × I → ℂ) : A (B z) = -z := by
    funext ri
    let v := fun j => z (ri.1,j)
    change (-(U.map star) *ᵥ (Uᵀ *ᵥ v)) ri.2 = -v ri.2
    rw [neg_mulVec, mulVec_mulVec, h₂, one_mulVec]
    rfl
  have hc : p.2 + B (p.1 + A p.2) = B p.1 := by
    rw [map_add, ha, add_left_comm, add_neg_cancel, add_zero]
  change chain A B (join p) = join (B p.1, _)
  rw [chain_apply, hc, hb, add_comm p.1, add_assoc, add_neg_cancel, add_zero]
  have he : A p.2 = -(rows (U.map star) p.2) := by
    funext ri
    exact congrFun (neg_mulVec (fun j => p.2 (ri.1,j)) (U.map star)) ri.2
  rw [he]

def digits (h : ℝ) (z : ℂ) : ℤ × ℤ :=
  (round (z / (h:ℂ)).re, round (z / (h:ℂ)).im)

theorem digits_value (h : ℝ) (z : ℂ) :
    Complex.mk ((digits h z).1 * h) ((digits h z).2 * h) = shift h z := by
  apply Complex.ext <;> simp [digits, shift, RoundedTaylor.nearest, RoundedTaylor.dyadic, mul_comm]

def displacement (N : ℕ) (A : Matrix I I ℂ) (k : Code N (I × I)) : Delta (I × I) :=
  fun i => digits (Grid.spacing N) (rows A (position ∘ k) i)

def deviation (h a : ℝ) := 3 * (2 + (2 * π) ^ 2) * (a * h) ^ 2

theorem accurate (hN : Even N) {U A : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ)
    (ha : ‖A - U‖ ≤ Grid.spacing N ^ 2) :
    Accurate (rows U) (displacement N A) (deviation (Grid.spacing N) (Fintype.card I)) := by
  refine ⟨fun z => (rows_unitary hu z).le, ?_⟩
  intro k y hy
  have he : liftDelta (Grid.spacing N) (displacement N A k) =
      fun i => shift (Grid.spacing N) (rows A (position ∘ k) i) := by
    funext i
    exact digits_value _ _
  rw [he, size, Fintype.sum_prod_type]
  exact array_error hN hu ha (fun r j => k (r,j)) (fun r j => y (r,j))
    (fun r j => mem_box.mp hy (r,j))

def finitePermutation (N : ℕ) (A : Matrix I I ℂ) : Equiv.Perm (Point N (I × I)) :=
  (action (displacement N (-(A.map star))) (displacement N Aᵀ)).symm

def ideal (U : Matrix I I ℂ) (s : Finset (Signals I → ℕ))
    (x : (Signals I → ℕ) → ℂ) (p : Pair (I × I)) : ℂ :=
  wave s x (join (rows Uᵀ p.1, -(rows (U.map star) p.2)))

def input (s : Finset (Signals I → ℕ)) (x : (Signals I → ℕ) → ℂ) (p : Pair (I × I)) : ℂ :=
  wave s x (join p)

def squaredBound (a l : ℕ) (h : ℝ) : ℝ :=
  total h (deviation h a) ((2:ℝ) * a^2 + l)

theorem permutation_norm (A : Matrix I I ℂ) (f : Point N (I × I) → ℂ) :
    ∑ p, ‖f ((finitePermutation N A).symm p)‖ ^ 2 = ∑ p, ‖f p‖ ^ 2 := by
  exact Equiv.sum_comp (finitePermutation N A).symm (fun p => ‖f p‖ ^ 2)

theorem supplied (hn : 4 ≤ N) (he : Even N) {U A : Matrix I I ℂ}
    (hu : U ∈ unitaryGroup I ℂ) (ha : ‖A - U‖ ≤ Grid.spacing N ^ 2)
    (s : Finset (Signals I → ℕ)) (x : (Signals I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l) :
    ∑ p, ‖amplitude ((finitePermutation N A).symm p) (input s x) -
      amplitude p (ideal U s x)‖ ^ 2 ≤ squaredBound (Fintype.card I) l (Grid.spacing N) := by
  have h₁ := accurate he (neg_conjugate_unitary hu) ((conjugate_error A U).trans ha)
  have h₂ := accurate he (transpose_mem_unitaryGroup_iff.mpr hu) ((transpose_error A U).trans ha)
  have hδ : 0 ≤ deviation (Grid.spacing N) (Fintype.card I) := by unfold deviation; positivity
  have h := three_steps hn he s x hx l hl hδ h₁ h₂
  have hstate :
      state s x (chain (rows (-(U.map star))) (rows Uᵀ)) = ideal U s x := by
    funext p
    rw [state, inverse_rows hu]
    rfl
  have hc : (Fintype.card (Signals I) : ℝ) = (2:ℝ) * Fintype.card I ^ 2 := by
    simp [Signals]
    ring
  rw [hstate, hc] at h
  exact h

theorem lemma_E_3 [Nonempty I] {κ : ℕ} (hκ : 2 ≤ κ)
    (H : Matrix I I ℂ) (hH : IsSelfAdjoint H) (hm : ‖H‖ ≤ 1)
    (s : Finset (Signals I → ℕ)) (x : (Signals I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l) :
    ∑ p, ‖amplitude ((finitePermutation (2 ^ (2*κ)) (RoundedTaylor.control κ H)).symm p)
      (input s x) - amplitude p (ideal (NormedSpace.exp (Complex.I • H)) s x)‖ ^ 2 ≤
      squaredBound (Fintype.card I) l (Grid.spacing (2 ^ (2*κ))) := by
  have he : Even (2 ^ (2*κ) : ℕ) := by
    rw [show 2*κ = (2*κ-1)+1 by omega, pow_succ]
    exact ⟨_, mul_two _⟩
  have hn : 4 ≤ (2 ^ (2*κ) : ℕ) := by
    exact (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact supplied hn he (Shears.taylor_control H hH hm κ).1 (control_spacing κ H hm) s x hx l hl

end FourierSchur.FiniteShears

end
end

-- Design Interval Action
section

/-! # Lemma 7.3. Restriction of balanced tensor powers to an active wire set -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.DesignInterval
open Model Control
open MPSCoordinates (index)
open DesignWalk (asMatrix rep)
open scoped Classical

variable {t n k a : ℕ}

theorem split_single (e : Layout n k a) (r s : Bits a) (q : Bits k) :
    split e (EuclideanSpace.single (pack e s q) 1) r =
    if r = s then EuclideanSpace.single q 1 else 0 := by
  apply PiLp.ext
  intro i
  have he : pack e r i = pack e s q ↔ r = s ∧ i = q := by
    constructor
    · intro h
      have hu := (splitBits e).symm.injective h
      exact ⟨congrArg Sigma.fst hu,congrArg (fun z : Σ _ : Bits a, Bits k => z.2) hu⟩
    · rintro ⟨rfl,rfl⟩; rfl
  rw [split_pack,PiLp.single_apply]
  simp only [he]
  by_cases h : r = s
  · simp only [h,true_and,if_true,PiLp.single_apply]
  simp only [h,false_and,if_false,PiLp.zero_apply]

theorem entry (e : Layout n k a) (V : UnitaryOn k)
    (p q : Fin (2^k)) (r s : Fin (2^a)) :
    (asMatrix n (extend e V)).val ((bitBlock e).symm (p,r)) ((bitBlock e).symm (q,s)) =
      if r = s then (asMatrix k V).val p q else 0 := by
  rw [bitBlock_symm,bitBlock_symm,DesignWalk.entry,← split_pack,extend_block,split_single]
  by_cases h : r = s
  · rw [if_pos (congrArg (index a).symm h),if_pos h,← DesignWalk.entry,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have hne : (index a).symm r ≠ (index a).symm s := fun he => h ((index a).symm.injective he)
  simp only [if_neg hne,if_neg h,map_zero,PiLp.zero_apply]

theorem balanced (e : Layout n k a) (V : UnitaryOn k) (i j : Ix t k) (r s : Ix t a) :
    Haar.balanced ((block t e).symm (i,r)).1 ((block t e).symm (i,r)).2
      ((block t e).symm (j,s)).1 ((block t e).symm (j,s)).2 (asMatrix n (extend e V)) =
      if r = s then Haar.balanced i.1 i.2 j.1 j.2 (asMatrix k V) else 0 := by
  let M := (asMatrix n (extend e V)).val
  change (∏ p, M ((bitBlock e).symm (i.1 p,r.1 p)) ((bitBlock e).symm (j.1 p,s.1 p)) *
    star (M ((bitBlock e).symm (i.2 p,r.2 p)) ((bitBlock e).symm (j.2 p,s.2 p)))) = _
  by_cases h : r = s
  · subst s
    rw [if_pos rfl]
    exact Finset.prod_congr rfl fun p _ => by simp only [M,entry,if_true]
  rw [if_neg h]
  by_cases h₁ : r.1 = s.1
  · have h₂ : ¬ ∀ p, r.2 p = s.2 p := fun z => h (Prod.ext h₁ (funext z))
    obtain ⟨p,hp⟩ := not_forall.mp h₂
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp only [M,entry,if_neg hp,star_zero,mul_zero])
  have h₂ : ¬ ∀ p, r.1 p = s.1 p := fun z => h₁ (funext z)
  obtain ⟨p,hp⟩ := not_forall.mp h₂
  exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp only [M,entry,if_neg hp,zero_mul])

theorem slice_rep (e : Layout n k a) (V : UnitaryOn k) (x : Vec t n) (r : Ix t a) :
    slice (block t e) r (rep t (2^n) (asMatrix n (extend e V)) x) =
      rep t (2^k) (asMatrix k V) (slice (block t e) r x) := by
  apply PiLp.ext
  intro i
  rw [slice_apply,DesignWalk.rep_apply,DesignWalk.rep_apply,
    ← Equiv.sum_comp (block t e).symm,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp only [balanced,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,slice_apply]

end FourierSchur.DesignInterval

end
end

-- Design Triple Layout
section

/-! # Lemma 7.3. The two bracketings of three adjacent intervals

Every positive and conjugate copy uses the same physical bit order.
The prefix first and suffix first decompositions therefore produce
identical triples, even for empty end blocks.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.DesignTriple
open DesignInterval Model
open MPSCoordinates (index)

variable {t n p q k l m : ℕ}

def front (h : k + l = n) : Layout n k l :=
  finSumFinEquiv.trans (finCongr h)

def back (h : k + l = n) : Layout n l k :=
  (Equiv.sumComm _ _).trans (front h)

theorem front_left (h : k + l = n) (i : Fin k) :
    (front h (.inl i)).val = i.val := rfl

theorem front_right (h : k + l = n) (i : Fin l) :
    (front h (.inr i)).val = k + i.val := rfl

theorem back_left (h : k + l = n) (i : Fin l) :
    (back h (.inl i)).val = k + i.val := rfl

theorem back_right (h : k + l = n) (i : Fin k) :
    (back h (.inr i)).val = i.val := rfl

variable (hp : k + l = p) (hq : l + m = q) (ha : p + m = n) (hb : k + q = n)

theorem first_bit (hp : k + l = p) (ha : p + m = n) (hb : k + q = n)
    (x : Fin (2^n)) :
    (bitBlock (front hp) (bitBlock (front ha) x).1).1 = (bitBlock (back hb) x).2 := by
  apply (index k).symm.injective
  funext i
  rw [bitBlock_left,bitBlock_left,bitBlock_right]
  exact congrArg ((index n).symm x) (Fin.ext rfl)

theorem middle_bit (x : Fin (2^n)) :
    (bitBlock (front hp) (bitBlock (front ha) x).1).2 =
      (bitBlock (front hq) (bitBlock (back hb) x).1).1 := by
  apply (index l).symm.injective
  funext i
  rw [bitBlock_right,bitBlock_left,bitBlock_left,bitBlock_left]
  exact congrArg ((index n).symm x) (Fin.ext rfl)

theorem last_bit (hq : l + m = q) (ha : p + m = n) (hb : k + q = n)
    (x : Fin (2^n)) :
    (bitBlock (front ha) x).2 = (bitBlock (front hq) (bitBlock (back hb) x).1).2 := by
  apply (index m).symm.injective
  funext i
  rw [bitBlock_right,bitBlock_right,bitBlock_left]
  apply congrArg ((index n).symm x)
  apply Fin.ext
  rw [front_right,back_left,front_right]
  omega

def from_left (t : ℕ) (hp : k + l = p) (ha : p + m = n) :
    Ix t n ≃ Ix t k × Ix t l × Ix t m :=
  (block t (front ha)).trans ((Equiv.prodCongr (block t (front hp)) (Equiv.refl _)).trans
    (Equiv.prodAssoc _ _ _))

def from_right (t : ℕ) (hq : l + m = q) (hb : k + q = n) :
    Ix t n ≃ Ix t k × Ix t l × Ix t m :=
  (block t (back hb)).trans ((Equiv.prodComm _ _).trans
    (Equiv.prodCongr (Equiv.refl _) (block t (front hq))))

theorem coincide (t : ℕ) :
    from_left t hp ha = from_right t hq hb := by
  apply Equiv.ext
  intro w
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact Prod.ext (funext fun u => first_bit hp ha hb (w.1 u))
      (funext fun u => first_bit hp ha hb (w.2 u))
  · exact Prod.ext (funext fun u => middle_bit hp hq ha hb (w.1 u))
      (funext fun u => middle_bit hp hq ha hb (w.2 u))
  · exact Prod.ext (funext fun u => last_bit hq ha hb (w.1 u))
      (funext fun u => last_bit hq ha hb (w.2 u))

theorem left_symm (hp : k + l = p) (ha : p + m = n)
    (A : Ix t k) (B : Ix t l) (C : Ix t m) :
    (from_left t hp ha).symm (A,B,C) =
      (block t (front ha)).symm ((block t (front hp)).symm (A,B),C) := rfl

theorem right_symm (hq : l + m = q) (hb : k + q = n)
    (A : Ix t k) (B : Ix t l) (C : Ix t m) :
    (from_right t hq hb).symm (A,B,C) =
      (block t (back hb)).symm ((block t (front hq)).symm (B,C),A) := rfl

end FourierSchur.DesignTriple

end
end

-- Design Walk
section

/-! # Lemma 7.3. From the comparison inequality to the entrywise design estimate -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.DesignWalk
open Model (UnitaryOn)
open MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator Classical
attribute [local instance] Haar.compact_group Haar.groupMeasurable Haar.groupBorel
  Haar.probability Haar.left_invariant

theorem projection_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K L : Submodule ℂ E} [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (h : K = L) :
    K.starProjection = L.starProjection := by
  subst L
  rfl

variable {I : Type} [Fintype I] [Nonempty I] {b : ℕ}

theorem balanced_estimate (S : I → UnitaryOn b) (t n : ℕ) (C δ : ℝ)
    (hc : 1 ≤ C) (h : Comparison (qubit t b) S C)
    (hn : 2*C*Fintype.card I * Real.log (1/δ) ≤ n) (hd : 0 < δ)
    (i j : Ind t (2^b)) :
    ‖(∑ k, ((design S n).p k : ℂ) *
      Haar.balanced i.1 i.2 j.1 j.2 ((design S n).U k)) -
      (∫ U, Haar.balanced i.1 i.2 j.1 j.2 U ∂Haar.measure (2^b))‖ ≤ δ := by
  rw [design_coeff,← haar_coeff]
  have he := coefficient_bound (qubit t b) S hc h n hd hn (basis j) (basis i)
    (norm_basis j) (norm_basis i)
  rw [projection_eq (fixed_qubit t b)] at he
  exact he

theorem lemma_7_3_comparison (S : I → UnitaryOn b) (T n : ℕ) (C δ : ℝ)
    (hc : 1 ≤ C) (h : ∀ t, t ≤ T → Comparison (qubit t b) S C)
    (hn : 2*C*Fintype.card I * Real.log (1/δ) ≤ n) (hd : 0 < δ) :
    (design S n).Good T δ := by
  intro t ht i k x y
  exact balanced_estimate S t n C δ hc (h t ht) hn hd (i,k) (x,y)

theorem lemma_7_3_positive (S : I → UnitaryOn b) (T n : ℕ) (C δ : ℝ)
    (hc : 1 ≤ C) (h : ∀ t, 1 ≤ t → t ≤ T → Comparison (qubit t b) S C)
    (hn : 2*C*Fintype.card I * Real.log (1/δ) ≤ n) (hd : 0 < δ) :
    (design S n).Good T δ := by
  intro t ht i k x y
  by_cases hz : t = 0
  · subst t
    simp [Haar.balanced,← Complex.ofReal_sum,(design S n).total,hd.le]
  · exact balanced_estimate S t n C δ hc (h t (by omega) ht) hn hd (i,k) (x,y)

/-- Direct corollary on a short chain. The comparison version above also
applies after the chain-length recursion. -/
theorem net_design (S : I → UnitaryOn b) (T n K : ℕ) (δ : ℝ) (hk : 1 ≤ K)
    (hinv : InverseClosed S) (h : ∀ t, 1 ≤ t → t ≤ T → EvenNet (qubit t b) S K)
    (hn : 32*(K:ℝ)^2*Fintype.card I * Real.log (1/δ) ≤ n) (hd : 0 < δ) :
    (design S n).Good T δ := by
  refine lemma_7_3_positive S T n (16*(K:ℝ)^2) δ ?_ ?_ ?_ hd
  · have h₁ : (1:ℝ) ≤ K := by exact_mod_cast hk
    nlinarith only [h₁]
  · intro t ht hT
    exact compare_even _ _ (h t ht hT) hinv
  · rwa [show 2*(16*(K:ℝ)^2) = 32*(K:ℝ)^2 by ring]

end FourierSchur.DesignWalk

end
end
