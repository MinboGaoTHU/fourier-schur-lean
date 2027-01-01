import FourierSchur.PulseGeneration.MatrixOutside

-- Digital Pulse Edge TM Matrix Interface
section

/-! The arithmetic and tensor kernels share an ordered matrix port. Transport is used only to interpret the tensor contract. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Input Params)
open ShearGatesWords (Block)
open OriginalAlphabet
open BitCircuit (width code loc code_loc)
open NandCompiler (join left right join_left join_right bits_ext)
variable {r b τ d m : ℕ}
namespace Order

open SmallCycleControl (tagged)
open PulseRoutePlace (transport)
open RowMove (combine tagged_order)
open TensorCall (InputWidth)
variable {e a p N : ℕ}

open SmallAmplifyTM (copies copies_succ)
open PulseRoutePlace (relabel padWires defect_norm)
open PulseCompact (defect)
open Arithmetic (Request)
variable {M : ℕ}

theorem padded_size (e : Fin m ≃ Fin n) (h : n ≤ N) : m+(N-n) = N := by
  have he : m = n := by simpa using Fintype.card_congr e
  rw [he,Nat.add_sub_of_le h]

theorem physical_room (e : Fin m ≃ Fin n) (h : n ≤ N) : m ≤ N :=
  (Nat.le_add_right _ _).trans_eq (padded_size e h)

def extend (e : Fin m ≃ Fin n) (h : n ≤ N) :=
  padWires e.symm (N-n) (Nat.add_sub_of_le h) (padded_size e h)

def ordered (e : Fin m ≃ Fin n) (h : n ≤ N) (C : Circuit N) :=
  relabel (extend e h) C

theorem ordered_length (e : Fin m ≃ Fin n) (h : n ≤ N) (C : Circuit N) :
    (ordered e h C).length = C.length := PulseRoutePlace.relabel_length _ _

theorem ordered_repeated (e : Fin m ≃ Fin n) (h : n ≤ N) (C : Circuit N) (q : ℕ) :
    copies (ordered e h C) q = ordered e h (copies C q) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [copies_succ,copies_succ,ih]
    exact (List.map_append ..).symm

theorem repeated (e : Fin m ≃ Fin n) (h : n ≤ N) (C : Circuit N) (q : ℕ)
    (x y : Space n) :
    ‖defect (copies (ordered e h C) q) (physical_room e h)
      (transport e.symm x) (transport e.symm y)‖ =
      ‖defect (copies C q) h x y‖ := by
  rw [ordered_repeated]
  exact defect_norm e.symm (N-n) (Nat.add_sub_of_le h) (padded_size e h) _ _ _ _ _

theorem interface_error (P : Circuit M)
    (hi : inSize r k τ b ≤ M) (ho : source r k τ + outSize b w ≤ M)
    (x : Input r k τ) (H : Block b w) (u v : Space (letters b))
    (hp : ∀ t : Space (letters b), run P (ReachPad hi (tagged (inlet x) t)) =
      ReachPad ho (tagged (inlet x) (tagged (matrix H) t)))
    (h : width (Block b w) + letters b ≤ N) (C : Circuit N) (q : ℕ) :
    let T := ordered (tensorOrder b w) h C
    let m := Guard.machine (source r k τ) q P T
    let pad := hi.trans (Nat.le_max_left M (source r k τ+N))
    ‖defect m pad (payloadState r k τ b (tagged (code x) u))
      (payloadState r k τ b (tagged (code x) v))‖ =
      ‖defect (copies C q) h (tagged (code H) u) (tagged (code H) v)‖ := by
  intro T m pad
  have he (t : Space (letters b)) :
      run P (ReachPad hi (payloadState r k τ b (tagged (code x) t))) =
      ReachPad ho (tagged (inlet x) (tensorState b w (tagged (code H) t))) := by
    rw [payload_apply,tensor_apply]
    exact hp _
  exact (Guard.active_error q T _ _
    (tensorState b w (tagged (code H) u)) (tensorState b w (tagged (code H) v))
    (inlet x) hi ho (physical_room (tensorOrder b w) h) (he u) (he v)).trans
      (repeated (tensorOrder b w) h C q _ _)

end Order

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Digital Pulse Edge TM Matrix Loads
section

/-! Complete semantic specification and size bound of the physical loader, at the exact binary parameter supplied by an outer machine. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Input Params)
open ShearGatesWords (Block)
open OriginalAlphabet
open BitCircuit (width code loc code_loc)
open NandCompiler (join left right join_left join_right bits_ext)
variable {r b τ d m : ℕ}
namespace Order

open SmallCycleControl (tagged)
open PulseRoutePlace (transport)
open RowMove (combine tagged_order)
open TensorCall (InputWidth)
variable {e a p N : ℕ}

open SmallAmplifyTM (copies copies_succ)
open PulseRoutePlace (relabel padWires defect_norm)
open PulseCompact (defect)
open Arithmetic (Request)
variable {M : ℕ}

open Arithmetic (output gain work bankWord key)
open Requests (index loader)
variable {q g : ℕ} {Z : Arithmetic.Request → ℤ} {P : Circuit M}

def Computes (r b k τ f : ℕ) (z : ℤ) (P : Circuit M) : Prop :=
  ∃ hi : inSize r k τ b ≤ M, ∃ ho : source r k τ + outSize b (f+τ+3) ≤ M,
  ∀ (x : Input r k τ) (v : Space (letters b)),
    run P (ReachPad hi (tagged (inlet x) v)) =
      ReachPad ho (tagged (inlet x) (tagged (matrix (output b f z x)) v))

theorem computes_all (Z : Arithmetic.Request → ℤ) (i : ℕ) :
    Computes (Requests.rank i) (Requests.dim i) (Requests.widthAxis i)
      (ticks (Requests.precision i)) (Arithmetic.work (Requests.precision i))
      (bankWord Z i.unpair.1).toInt (loader Z i) := by
  refine ⟨(Requests.shape i).front,(Requests.shape i).fits,?_⟩
  intro x v
  exact Requests.loads Z i x v

theorem computes {r' b' k' d' t' i : ℕ} (Z : Arithmetic.Request → ℤ)
    (hr : Requests.rank i = r') (hb : Requests.dim i = b')
    (hk : Requests.widthAxis i = k') (hd : Requests.precision i = d')
    (ht : i.unpair.1 = t') :
    Computes r' b' k' (ticks d') (Arithmetic.work d') (bankWord Z t').toInt (loader Z i) ∧
      (loader Z i).length ≤ Arithmetic.stageLoad r' b' k' (ticks d') (Arithmetic.work d') := by
  subst r' b' k' d' t'
  exact ⟨computes_all _ _,Requests.cost _ _⟩

theorem at_request (Z : Arithmetic.Request → ℤ) (hr : 0 < r) (hb : 2*r ≤ b)
    (hq : 0 < q) (hd : 0 < d) :
    Computes r b (2*d) (ticks d) (Arithmetic.work d)
      (bankWord Z (key r q d)).toInt (loader Z (index r b q d)) ∧
    (loader Z (index r b q d)).length ≤ Arithmetic.stageLoad r b (2*d) (ticks d) (Arithmetic.work d) := by
  obtain ⟨a,b',_,e,h,hk⟩ := Requests.parse hr hb hq hd
  exact computes Z a b' h e hk

end Order

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Digital Pulse Edge TM Matrix Interpret
section

/-! Pull the defect back through the interpretation isometry. This does not add an arbitrary permutation to the physical printer. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Input Params)
open ShearGatesWords (Block)
open OriginalAlphabet
open BitCircuit (width code loc code_loc)
open NandCompiler (join left right join_left join_right bits_ext)
variable {r b τ d m : ℕ}
namespace Order

open SmallCycleControl (tagged)
open PulseRoutePlace (transport)
open RowMove (combine tagged_order)
open TensorCall (InputWidth)
variable {e a p N : ℕ}

open SmallAmplifyTM (copies copies_succ)
open PulseRoutePlace (relabel padWires defect_norm)
open PulseCompact (defect)
open Arithmetic (Request)
variable {M : ℕ}

open Arithmetic (output gain work bankWord key)
open Requests (index loader)
variable {q g : ℕ} {Z : Arithmetic.Request → ℤ} {P : Circuit M}

open SmallCycleControl (registers Digit)
open PulseCompact (payloadWidth totalWidth)
open PulseSparsePlace (Controls)
open Guard (port machine device selected_controls guarded_error span)
open scoped ShearGatesPhysical
variable {K : ℕ} {δ ε : ℝ} {C : Circuit N} {F : Circuit (N+1)}

def logical (e : Fin m ≃ Fin n) (h : m ≤ N) (V : Circuit N) :=
  ordered e.symm h V

theorem interpreted (e : Fin m ≃ Fin n) (h : m ≤ N) (V : Circuit N) (x y : Space n) :
    ‖defect (logical e h V) (physical_room e.symm h) x y‖ =
      ‖defect V h (transport e.symm x) (transport e.symm y)‖ := by
  have he (u : Space n) : transport e (transport e.symm u) = u := by
    apply PiLp.ext
    intro i
    rw [PulseRoutePlace.transport_apply,PulseRoutePlace.transport_apply]
    rw [show (i ∘ e) ∘ e.symm = i by funext j; simp]
  have ht := defect_norm e (N-m) (Nat.add_sub_of_le h) (padded_size e.symm h) h
    (physical_room e.symm h) V (transport e.symm x) (transport e.symm y)
  rw [he,he] at ht
  exact ht

def enclosing (K b : ℕ) (e : Fin m ≃ Fin n) :=
  combine (Equiv.refl (Fin (registers (K+b^2)))) e

theorem reorder_flag {X : Type} (e : Fin m ≃ Fin n) (d : X → Digit (b^2))
    (v : X → Space n) (x : FlagInput X K b n) :
    transport (enclosing K b e).symm (guarded K d v x) =
      guarded K d (fun t => transport e.symm (v t))
        (Sum.map id (Prod.map id (transport e.symm)) x) := by
  rw [guarded,enclosing,RowMove.tagged_order]
  cases x <;> rfl

theorem selected {X : Type} (e : Fin m ≃ Fin n) (d : X → Digit (b^2))
    (v w : X → Space n) (hK : 0 < K) (hε : 0 ≤ ε) (h : m ≤ N) (hf : Controls C F)
    (hc : ∀ t, ‖defect C h (transport e.symm (v t)) (transport e.symm (w t))‖ ≤ ε)
    (x : FlagInput X K b n) :
    let u := Guard.applyPower K b 1 F
    let p := port K b h
    ‖defect (logical (enclosing K b e) p u)
      (physical_room (enclosing K b e).symm p) (guarded K d v x) (guarded K d w x)‖ ≤ ε := by
  intro u p
  rw [interpreted,reorder_flag,reorder_flag]
  refine guarded_error hK 1 h hf d (fun t => transport e.symm (v t))
    (fun t => transport e.symm (w t)) hε ?_ _
  intro t
  rw [copies_succ]
  exact hc t

end Order

end FourierSchur.DigitalPulse.Edge.Binary

end
end
