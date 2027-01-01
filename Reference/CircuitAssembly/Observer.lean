import Reference.MatrixMultiplication.TreeBound
import Reference.PulseGeneration.Flag
import Reference.TensorPowers.Rate
import Reference.CollectiveSwaps.WideStamp
import Reference.SparsePulses.SampleFull
import Reference.ExteriorPowers.ExteriorSparseAsk
import Reference.CollectiveSwaps.Seed

-- Main Install Observer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A future pair of coin wires remains a spectator, even for the
workspace-clearing tests used by earlier stages. Both directions are
needed because the gate list contains the adjoint of every prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainInstall.Hook
open Model SmallReflection
open NandCompiler (ket zeros)
open scoped Classical
variable {n k p b : ℕ} {P Q C : Bits n → Bool} {U V : UnitaryOn n}

def blank (e : Layout n 2 b) (x : Bits n) : Bool := decide ((splitBits e x).2 = zeros 2)

def Preserves (C : Bits n → Bool) (U : UnitaryOn n) : Prop :=
  ∀ v, projection C (U v) = U (projection C v)

theorem Preserves.inverse (h : Preserves C U) : Preserves C U.symm := by sorry

theorem Preserves.seq (h : Preserves C U) (g : Preserves C V) : Preserves C (U.trans V) := by sorry

theorem phase_preserves (C P : Bits n → Bool) (b : Bool) : Preserves C (phase P b) := by sorry

theorem Preserves.walk (h : Preserves C U) (P Q : Bits n → Bool) :
    Preserves C (Hook.walk P Q U) := by sorry

theorem field_preserves (e : Layout n 2 b) (f : Layout n k p)
    (hd : ∀ (i : Fin 2) (j : Fin k), e (.inl i) ≠ f (.inl j)) (W : UnitaryOn k) :
    Preserves (blank e) (extend f W) := by sorry

theorem absorb (h : ∀ x, P x = true → C x = true) (v : Space n) :
    projection P (projection C v) = projection P v := by sorry

theorem part (h : ∀ x, P x = true → C x = true) {v : Space n}
    (hv : projection P v = v) : projection C v = v := by sorry

theorem sandwich (e : Layout n 2 b) (R : UnitaryOn 2)
    (hR : R (ket (zeros 2)) (zeros 2) = (2:ℂ)⁻¹)
    {z : Space n} (hz : projection (blank e) z = z) :
    projection (blank e) (extend e R z) = (2:ℂ)⁻¹ • z := by sorry

end FourierSchur.MainInstall.Hook

end
end

-- Main Install Reservoir
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single fixed pair of tests checks the entire reservoir. The last
unused wire avoids a special binary request for an empty reservoir. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainInstall.Hook
open Model
open NandCompiler (join zeros left right join_left join_right)
open Control (flat)
open BinaryQFT (transform localLayout layout_active)
open SmallUniform (conjunction conjunction_sets blankTest blank_flag fieldAt)
open SmallReflectionTM (Sets)
open scoped Classical
variable {n j k b r a' H : ℕ} {ι : Type} [Fintype ι] {P Q : Bits n → Bool}
  {X Y : ι → Space n} {U : UnitaryOn n} {a : ι → ℝ} {δ : ℝ}

def accepts (P : Bits n → Bool) (r : ℕ) (x : Bits (n+r)) :=
  P (x ∘ left n r) && decide (x ∘ right n r = zeros r)

theorem accepts_join (P : Bits n → Bool) (x : Bits n) (y : Bits r) :
    accepts P r (join x y) = (P x && decide (y = zeros r)) := by sorry

theorem accepts_clean (P : Bits n → Bool) (r : ℕ) (x : Space n) :
    projection (accepts P r) (clean n r x) = clean n r (projection P x) := by sorry

def reserve (X : ι → Space n) (r : ℕ) (i : ι) := clean n r (X i)

theorem wave_reserve (X : ι → Space n) (r : ℕ) (t : ι → ℂ) :
    wave (reserve X r) t = clean n r (wave X t) := by sorry

theorem Sector.reserve (h : Sector P Q U X Y a δ) (r : ℕ) :
    Sector (accepts P r) (accepts Q r) (extend (flat n r) U)
      (Hook.reserve X r) (Hook.reserve Y r) a δ := by sorry

theorem prefix_fits (n r : ℕ) : 0+n ≤ n+(r+1) := by sorry

def examine (r : ℕ) (ha : 3+a' ≤ H) (hr : 3+(r+1) ≤ H)
    (T : Circuit (n+(1+a'))) : Circuit (n+(r+1)+(1+H)) :=
  conjunction (prefix_fits n r) (le_refl (n+(r+1))) ha hr T (blankTest r)

theorem examine_sets {T : Circuit (n+(1+a'))} (hT : Sets P T) (r : ℕ)
    (ha : 3+a' ≤ H) (hr : 3+(r+1) ≤ H) :
    Sets (accepts P (r+1)) (examine r ha hr T) := by sorry

def socket (n : ℕ) (hk : k < j) : Fin 2 ↪ Fin (n+(2*j+1)) :=
  ⟨fun i => ⟨n+2*k+i.val,by omega⟩, by
    intro i l h
    have hh : n+2*k+i.val = n+2*k+l.val := congrArg Fin.val h
    exact Fin.ext (by omega)⟩

def port (n : ℕ) (hk : k < j) := localLayout (socket n hk)

theorem port_val (n : ℕ) (hk : k < j) (i : Fin 2) :
    (port n hk (.inl i)).val = n+2*k+i.val := by sorry

theorem free (P : Bits n → Bool) (hk : k < j) (x : Bits (n+(2*j+1)))
    (hx : accepts P (2*j+1) x = true) : blank (port n hk) x = true := by sorry

theorem base_free (hk : k < j) (U : UnitaryOn n) :
    Preserves (blank (port n hk)) (extend (flat n (2*j+1)) U) := by sorry

theorem pair_free (n : ℕ) {l : ℕ} (hk : k < j) (hl : l < j) (h : l < k)
    (R : UnitaryOn 2) :
    Preserves (blank (port n hk)) (extend (port n hl) R) := by sorry

end FourierSchur.MainInstall.Hook

end
end

-- Main Install Injection
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reusing the same predicates after each cubic step. Coin k is
untouched by all preceding stages and halving therefore holds for the
adjoint as well as the forward operator. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainInstall.Hook
open Model
open NandCompiler (ket zeros)
open Control (flat)
open BinaryQFT (transform)
open FlagFourier (transform_zero inverse_zero)
open scoped Classical
variable {n j k b : ℕ} {ι : Type} [Fintype ι] {P Q : Bits n → Bool}
  {X Y : ι → Space n} {U : UnitaryOn n} {a : ι → ℝ} {δ : ℝ}

def coin (e : Layout n 2 b) := extend e (run (transform 2))

theorem front (e : Layout n 2 b) (h : Preserves (blank e) U)
    (hp : ∀ x, P x = true → blank e x = true)
    (hq : ∀ x, Q x = true → blank e x = true)
    {z : Space n} (hz : projection P z = z) :
    projection Q ((U.trans (coin e)) z) = (2:ℂ)⁻¹ • projection Q (U z) := by sorry

theorem back (e : Layout n 2 b) (h : Preserves (blank e) U)
    (hp : ∀ x, P x = true → blank e x = true)
    (hq : ∀ x, Q x = true → blank e x = true)
    {z : Space n} (hz : projection Q z = z) :
    projection P ((U.trans (coin e)).symm z) = (2:ℂ)⁻¹ • projection P (U.symm z) := by sorry

theorem scale_down {x y : Space n} {r : ℝ} (h : ‖x-y‖ ≤ r) :
    ‖(2:ℂ)⁻¹ • x-(2:ℂ)⁻¹ • y‖ ≤ r := by sorry

theorem Sector.add_coin (g : Sector P Q U X Y a δ) (e : Layout n 2 b)
    (h : Preserves (blank e) U)
    (hp : ∀ x, P x = true → blank e x = true)
    (hq : ∀ x, Q x = true → blank e x = true) :
    Sector P Q (walk P Q (U.trans (coin e))) X Y
      (fun i => boost (a i)) (15*δ) := by sorry

def installation (P Q : Bits n → Bool) (U : UnitaryOn n) (j : ℕ) :
    (k : ℕ) → k ≤ j → UnitaryOn (n+(2*j+1))
  := Nat.rec (motive:=fun k => k ≤ j → UnitaryOn (n+(2*j+1)))
    (fun _ => extend (flat n (2*j+1)) U)
    (fun k prev h => walk (accepts P (2*j+1)) (accepts Q (2*j+1))
      ((prev (Nat.le_of_succ_le h)).trans (coin (port n h))))

theorem installation_next (P Q : Bits n → Bool) (U : UnitaryOn n) (j k : ℕ) (h : k+1 ≤ j) :
    installation P Q U j (k+1) h = walk (accepts P (2*j+1)) (accepts Q (2*j+1))
      ((installation P Q U j k (Nat.le_of_succ_le h)).trans (coin (port n h))) := by sorry

theorem available (P Q : Bits n → Bool) (U : UnitaryOn n) (h : k ≤ j)
    (l : ℕ) (hl : l < j) (hkl : k ≤ l) :
    Preserves (blank (port n hl)) (installation P Q U j k h) := by sorry

theorem Sector.installation (g : Sector P Q U X Y a δ) (h : k ≤ j) :
    Sector (accepts P (2*j+1)) (accepts Q (2*j+1)) (Hook.installation P Q U j k h)
      (Hook.reserve X (2*j+1)) (Hook.reserve Y (2*j+1)) (fun i => gain (a i) k)
      (15^k*δ) := by sorry

end FourierSchur.MainInstall.Hook

end
end

-- Main Install Stage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical coin insertion, signed tests and the identical reversed
prefix in one gate list. The flag and both test computations share a
single workspace outside the coin reservoir. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.MainInstall.Hook
open Model SmallReflection SmallReflectionTM
open BinaryQFT (transform transform_cost)
open Control (flat place run_place place_length)
open scoped Classical
variable {n k j a b H : ℕ} {P Q : Bits n → Bool} {U V : UnitaryOn n}

def Executes (A : Circuit (n+b)) (U : UnitaryOn n) : Prop :=
  ∀ z, run A (clean n b z) = clean n b (U z)

theorem Executes.raise (A : Circuit n) (b : ℕ) :
    Executes (place (flat n b) A) (run A) := by sorry

theorem Executes.append {A B : Circuit (n+b)} (h : Executes A U) (g : Executes B V) :
    Executes (A++B) (U.trans V) := by sorry

theorem Executes.reverse {A : Circuit (n+b)} (h : Executes A U) :
    Executes (dagger A) U.symm := by sorry

theorem Executes.cubic {A S D : Circuit (n+b)} (h : Executes A U)
    (hs : Executes S (phase Q true)) (hd : Executes D (phase P false)) :
    Executes (SmallAmplify.program A S D 1) (walk P Q U) := by sorry

def full (n j H : ℕ) := n+(2*j+1)+(1+H)

def rotate (n H : ℕ) (h : k < j) : Circuit (full n j H) :=
  place (flat (n+(2*j+1)) (1+H)) (place (port n h) (transform 2))

theorem rotates (n H : ℕ) (h : k < j) :
    Executes (rotate n H h) (coin (port n h)) := by sorry

theorem rotate_cost (n H : ℕ) (h : k < j) : (rotate n H h).length ≤ 6 := by sorry

def beginAt (A : Circuit n) (j H : ℕ) : Circuit (full n j H) :=
  place (flat (n+(2*j+1)) (1+H)) (place (flat n (2*j+1)) A)

theorem begin_run (A : Circuit n) (j H : ℕ) :
    Executes (beginAt A j H) (extend (flat n (2*j+1)) (run A)) := by sorry

def stages (A : Circuit n) (j H : ℕ) (S D : Circuit (full n j H)) :
    (k : ℕ) → k ≤ j → Circuit (full n j H)
  := Nat.rec (motive:=fun k => k ≤ j → Circuit (full n j H))
    (fun _ => beginAt A j H)
    (fun k prev h => SmallAmplify.program
      (prev (Nat.le_of_succ_le h) ++ rotate n H h) S D 1)

theorem stages_start (A : Circuit n) (j H : ℕ) (S D : Circuit (full n j H)) (h : 0 ≤ j) :
    stages A j H S D 0 h = beginAt A j H := by sorry

theorem stages_next (A : Circuit n) (j H : ℕ) (S D : Circuit (full n j H)) (k : ℕ) (h : k+1 ≤ j) :
    stages A j H S D (k+1) h = SmallAmplify.program
      (stages A j H S D k (Nat.le_of_succ_le h) ++ rotate n H h) S D 1 := by sorry

theorem stages_run (A : Circuit n) {S D : Circuit (full n j H)}
    (hs : Executes S (phase (accepts Q (2*j+1)) true))
    (hd : Executes D (phase (accepts P (2*j+1)) false))
    (h : k ≤ j) : Executes (stages A j H S D k h) (installation P Q (run A) j k h) := by sorry

def amplifier (A : Circuit n) (j : ℕ) (ha : 3+a ≤ H) (hb : 3+b ≤ H)
    (hr : 3+(2*j+1) ≤ H) (T : Circuit (n+(1+a))) (R : Circuit (n+(1+b))) :=
  stages A j H (reflect true (examine (2*j) hb hr R))
    (reflect false (examine (2*j) ha hr T)) j le_rfl

theorem amplifier_run (A : Circuit n) (j : ℕ) (ha : 3+a ≤ H) (hb : 3+b ≤ H)
    (hr : 3+(2*j+1) ≤ H) {T : Circuit (n+(1+a))} {R : Circuit (n+(1+b))}
    (hT : Sets P T) (hR : Sets Q R) :
    Executes (amplifier A j ha hb hr T R) (installation P Q (run A) j j le_rfl) := by sorry

theorem stages_cost (A : Circuit n) (S D : Circuit (full n j H)) (h : k ≤ j) :
    (stages A j H S D k h).length + (S.length+D.length+18) ≤
      3^k * (A.length + (S.length+D.length+18)) := by sorry

end FourierSchur.MainInstall.Hook

end
end

-- Exterior Sparse Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical sweep scans the sorted directory in order. The
address sequence of its live rows agrees with the exact retained
group-product order, including all repetitions of a data group. -/
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open PulseSparse (Frame key key_mono selected selected_iff selected_once opened opened_rep
  occupied blocked)
open ExteriorHaar (Register W rawGroups route routing)
open ExteriorFlow (phase install Choice)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {p m K k l : ℕ}

def address (B : Frame p 1 m K) (i : Fin m) : Option (Fin (2^p)) :=
  if selected B i then some ⟨((opened B).2.1 i).1.val % 2^p,Nat.mod_lt _ (Nat.two_pow_pos p)⟩
  else none

def addresses (B : Frame p 1 m K) := (List.finRange m).filterMap (address B)

theorem address_spec (B : Frame p 1 m K) (i : Fin m) (a : Fin (2^p)) :
    address B i = some a ↔ selected B i = true ∧ ((opened B).2.1 i).1 = PulseSparse.key a := by sorry

theorem address_strict (B : Frame p 1 m K) : (addresses B).SortedLT := by sorry

theorem address_mem (B : Frame p 1 m K) (hb : blocked B = false) (a : Fin (2^p)) :
    a ∈ addresses B ↔ a ∈ occupied B.q := by sorry

theorem addresses_sorted (B : Frame p 1 m K) (hb : blocked B = false) :
    addresses B = (occupied B.q).sort (· ≤ ·) := by sorry

def before (B : Frame p 1 m K) (j : ℕ) :=
  (((List.finRange m).take j).filterMap (address B)).reverse

theorem before_zero (B : Frame p 1 m K) : before B 0 = [] := by sorry

theorem before_all (B : Frame p 1 m K) : before B m = (addresses B).reverse := by sorry

theorem before_slot (B : Frame p 1 m K) (i : Fin m) :
    before B (i.val+1) = (address B i).toList ++ before B i.val := by sorry

theorem before_live (B : Frame p 1 m K) (i : Fin m) (a : Fin (2^p))
    (ha : address B i = some a) :
    before B (i.val+1) = a :: before B i.val := by sorry

theorem before_idle (B : Frame p 1 m K) (i : Fin m) (hi : selected B i = false) :
    before B (i.val+1) = before B i.val := by sorry

theorem Same.address_eq {A B : Frame p 1 m K} (h : Same A B) : address A = address B := by sorry

theorem Same.before_eq {A B : Frame p 1 m K} (h : Same A B) (j : ℕ) :
    before A j = before B j := by sorry

theorem before_step (B : Frame p 1 m K) (i : Fin m)
    (d : Bool) (c : Choice) (t : ℝ) (x : W k l (2^p) 1) :
    let Y := rawGroups k l 1 d c (before B i.val) t x
    rawGroups k l 1 d c (before B (i.val+1)) t x =
      match address B i with
      | some a => phase (ExteriorHaar.standardHamilton k l 1 d c.1 c.2.1 a) (-t) Y
      | none => Y := by sorry

attribute [local irreducible] ExteriorFlow.phase ExteriorFlow.install ExteriorHaar.route ExteriorHaar.routing ExteriorHaar.rawGroups
theorem sweep_exact (B : Frame p 1 m K) (hb : blocked B = false)
    (z : Register (2^p) 1) (hg : ∃ n : ℕ, 2^p = 2^n)
    (d : Bool) (c : Choice) (t : ℝ) (x : W k l (2^p) 1)
    (u : Digits p k) (v : Digits p l) (he : occupied B.q = visit c.1 u v) :
    let R := route k l (routing 1 hg d c)
    (R (phase (install (g:=2^p) k l 1 hg d c).hamilton (-t) x) z).val (u,v) =
      (rawGroups k l 1 d c (addresses B).reverse t (R x) z).val (u,v) := by sorry

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Flow Sparse Domain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Storage along every signed G.1 trajectory. One extra group of K
directory rows suffices even for reversing the call at the last mark.
The ideal point used for that reversal is still in the good subspace. -/
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 6700
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 1700
noncomputable section
namespace FourierSchur.ExteriorFlow.Program.Directory
open ExteriorHaar (W)
open ExteriorJoin.Indexed (Supported evolve_supported guard_supported)
open OriginalAlphabet.PulseAddress (total)
open OriginalAlphabet.PulseAddress.Bank (total_pos)
open HaarDynamics (PulseChoice)
open HaarLoops (States)
open PaddedPhysical (countPower schedule)
open HaarFinalParam (degree)
open HaarTail (capacity)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {k l K j L : ℕ}

def banks (L K : ℕ) := (total L+1)*K

theorem prefix_space (hk : k ≤ K) (hl : l ≤ K) (hg : ∃ b : ℕ, 2^j = 2^b)
    (dual : Bool) (D : Haar.Design (2^j*1)) (ψ : States k l (2^j) 1)
    (L : ℕ) (y u : ℝ) (i : ℕ) (hi : i < total L) (z : Fin D.n) (q : PulseChoice) :
    let x := prefixState hg dual L y u (ready dual D ψ) i z
    let P := discard k l 1 hg dual L q
    ExteriorJoin.Indexed.Supported ((total L-1)*K) (x - P x) := by sorry

attribute [local irreducible] ExteriorFlow.phase ExteriorFlow.install ExteriorJoin.Indexed.Supported
theorem step_space (hL : 0 < L) (hk : k ≤ K) (hl : l ≤ K)
    (hg : ∃ b : ℕ, 2^j = 2^b) (dual : Bool) (q : PulseChoice)
    (x : W k l (2^j) 1) (hx : ExteriorJoin.Indexed.Supported ((total L-1)*K) x)
    (hP : discard k l 1 hg dual L q x = 0) (t : ℝ) :
    let y := phase (generator k l (2^j) 1 dual (choice q)) (-t) x
    ExteriorJoin.Indexed.Supported (total L*K) y ∧ discard k l 1 hg dual L q y = 0 ∧ ‖y‖ = ‖x‖ ∧
    phase (generator k l (2^j) 1 dual (choice q)) (- -t) y = x := by sorry

theorem capacity_gap (L K : ℕ) : total L*K + K = banks L K := by sorry

end FourierSchur.ExteriorFlow.Program.Directory

end
end

-- Exterior Sparse Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single intermediate array indexed by the physical storage
addresses and the two data words. The required prefix depends on the
basis label. The array is defined even at overflowing addresses. On
any supported input it starts and ends at the exact routed amplitudes. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open PulseSparse (Frame selected key opened occupied blocked domain)
open PulseSlot.Variable.Flex (asks)
open ExteriorHaar (Register W rawGroups route routing)
open ExteriorFlow (phase install Choice)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {p m n K k l : ℕ}

abbrev Label (p m k l : ℕ) := Archive p m × (Digits p k × Digits p l)

variable (cL : PulseSlot.Variable.Frame p 0 K k) (cR : PulseSlot.Variable.Frame p 0 K l)
  (v : Choice)

def desk (E : Label p m k l) : Frame p 1 m K :=
  make (fun _ => asks (Ask.masked cL cR v.1 E.2.1 E.2.2)) v.2.1 E.1.val E.1.property

theorem desk_occupied (E : Label p m k l) :
    occupied (desk cL cR v E).q = visit v.1 E.2.1 E.2.2 := by sorry

def line (d : Bool) (t : ℝ) (x : W k l (2^p) 1) (j : ℕ) (E : Label p m k l) :=
  (rawGroups k l 1 d v (before (desk cL cR v E) j) t x E.1.val).val E.2

theorem line_begin (d : Bool) (t : ℝ) (x : W k l (2^p) 1) (E : Label p m k l) :
    line cL cR v d t x 0 E = (x E.1.val).val E.2 := by sorry

theorem line_live (d : Bool) (t : ℝ) {x : W k l (2^p) 1} (hx : Supported n x)
    (hm : n+K ≤ m) (E : Label p m k l) (L : List (Fin (2^p)))
    (h : (rawGroups k l 1 d v L t x E.1.val).val E.2 ≠ 0) :
    blocked (desk cL cR v E) = false := by sorry

theorem line_end (hg : ∃ a : ℕ, 2^p = 2^a) (d : Bool) (t : ℝ) {x : W k l (2^p) 1}
    (hx : Supported n x) (hm : n+K ≤ m) (E : Label p m k l) :
    let R := route k l (routing 1 hg d v)
    line cL cR v d t (R x) m E = (R (phase (install k l 1 hg d v).hamilton (-t) x) E.1.val).val E.2 := by sorry

theorem line_idle (d : Bool) (t : ℝ) (x : W k l (2^p) 1) (i : Fin m)
    (E : Label p m k l) (hi : selected (desk cL cR v E) i = false) :
    line cL cR v d t x (i.val+1) E = line cL cR v d t x i.val E := by sorry

theorem line_group (d : Bool) (t : ℝ) (x : W k l (2^p) 1) (i : Fin m)
    (E : Label p m k l) (a : Fin (2^p)) (ha : address (desk cL cR v E) i = some a) :
    let Y := rawGroups k l 1 d v (before (desk cL cR v E) i.val) t x
    line cL cR v d t x (i.val+1) E =
      (phase (ExteriorHaar.standardHamilton k l 1 d v.1 v.2.1 a) (-t) Y E.1.val).val E.2 := by sorry

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Station
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Sorting the directory determines an address and a history for
each active row. Both are constant on the whole corresponding local
fiber, including coefficient labels not in the initial support. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 6100
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1550
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open PulseSparse (Frame selected_iff occupied blocked domain)
open PulseSlot.Variable.Flex (asks)
open ExteriorTint.Local (Fiber Field setWord replace_twice)
open ExteriorFlow (Choice)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {p k l K m : ℕ} {q w : Bool} {a : Fin (2^p)}

abbrev Raw (p k l : ℕ) := ExteriorTint.Local.Label k l (2^p) 1

def archive (E : Raw p k l) (h : Fits m E.1) : Label p m k l := (⟨E.1,h⟩,E.2)

theorem request_constant (K : ℕ) (z : Fiber k l 1 q w a)
    (u v : Fiber.Payload z) :
    PulseSparse.requests K (w,(Fiber.restore z u).2) =
      PulseSparse.requests K (w,(Fiber.restore z v).2) := by sorry

theorem restore_edit (z : Fiber k l 1 q w a) (u v : Fiber.Payload z) :
    (Fiber.restore z v).1 = edit (Fiber.restore z u).1 q a (v.2 0) := by sorry

variable (cL : PulseSlot.Variable.Frame p 0 K k) (cR : PulseSlot.Variable.Frame p 0 K l)
    (v : Choice) (i : Fin m)

def ticket (a : Fin (2^p)) (E : Raw p k l) : Option (List (Fin (2^p))) :=
  if h : Fits m E.1 then
    let B := desk cL cR v (archive E h)
    if address B i = some a then some (before B i.val) else none
  else none

theorem ticket_spec (a : Fin (2^p)) (E : Raw p k l) (G : List (Fin (2^p))) :
    ticket cL cR v i a E = some G ↔
      ∃ h : Fits m E.1, address (desk cL cR v (archive E h)) i = some a ∧
        before (desk cL cR v (archive E h)) i.val = G := by sorry

theorem ticket_move (z : Fiber k l 1 v.2.1 v.1 a)
    (u f : Fiber.Payload z) (G : List (Fin (2^p)))
    (ht : ticket cL cR v i a (Fiber.restore z u) = some G) :
    ticket cL cR v i a (Fiber.restore z f) = some G := by sorry

theorem ticket_constant (z : Fiber k l 1 v.2.1 v.1 a) (u f : Fiber.Payload z) :
    ticket cL cR v i a (Fiber.restore z u) = ticket cL cR v i a (Fiber.restore z f) := by sorry

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Mass
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Norm accounting for a coherent physical row. A single directory
position can represent different active groups and different sweep
prefixes in different branches. Split the squared change over the
possible active groups, then sum each contribution on complete fibers.
This proves the intermediate ideal isometry without summing errors
over alphabet labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6250
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 1600
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open ExteriorHaar (W rawGroups standardHamilton)
open ExteriorTint.Local (Fiber)
open ExteriorFlow (phase Choice)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {p k l K m : ℕ}
variable (cL : PulseSlot.Variable.Frame p 0 K k) (cR : PulseSlot.Variable.Frame p 0 K l)
    (v : Choice) (d : Bool) (t : ℝ) (x : W k l (2^p) 1)

def cell (m j : ℕ) (E : Raw p k l) : ℝ :=
  if h : Fits m E.1 then ‖line cL cR v d t x j (archive E h)‖^2 else 0

def flux (i : Fin m) (a : Fin (2^p)) (E : Raw p k l) : ℝ :=
  match ticket cL cR v i a E with
  | none => 0
  | some G =>
    let Y := rawGroups k l 1 d v G t x
    let Z := phase (standardHamilton k l 1 d v.1 v.2.1 a) (-t) Y
    ‖(Z E.1).val E.2‖^2 - ‖(Y E.1).val E.2‖^2

theorem flux_zero (i : Fin m) (a : Fin (2^p)) :
    ∑ E, flux cL cR v d t x i a E = 0 := by sorry

theorem flux_row (i : Fin m) (E : Raw p k l) :
    cell cL cR v d t x m (i.val+1) E - cell cL cR v d t x m i.val E =
      ∑ a, flux cL cR v d t x i a E := by sorry

theorem cell_step (i : Fin m) :
    ∑ E, cell cL cR v d t x m (i.val+1) E = ∑ E, cell cL cR v d t x m i.val E := by sorry

theorem cells_start (hx : Supported m x) :
    ∑ E, cell cL cR v d t x m 0 E = ‖x‖^2 := by sorry

theorem cell_norm (hx : Supported m x) (j : ℕ) (hj : j ≤ m) :
    ∑ E, cell cL cR v d t x m j E = ‖x‖^2 := by sorry

theorem line_norm (hx : Supported m x) (j : ℕ) (hj : j ≤ m) :
    ∑ E : Label p m k l, ‖line cL cR v d t x j E‖^2 = ‖x‖^2 := by sorry

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Volume
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! At an arbitrary physical address, count exactly the amplitudes
charged to nonempty local invocations. Summing every active block
over every possible address label costs at most one input norm. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open ExteriorHaar (W rawGroups)
open ExteriorTint.Local (Fiber)
open ExteriorFlow (Choice)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {p k l K m : ℕ} {q w : Bool} {a : Fin (2^p)}

def anchor (z : Fiber k l 1 q w a) : Fiber.Payload z := (fun _ => 0,fun _ => 0)

variable (cL : PulseSlot.Variable.Frame p 0 K k) (cR : PulseSlot.Variable.Frame p 0 K l)
    (v : Choice) (i : Fin m) (d : Bool) (t : ℝ) (x : W k l (2^p) 1)

def history (z : Fiber k l 1 v.2.1 v.1 a) :=
  ticket cL cR v i a (Fiber.restore z (anchor z))

def score (z : Fiber k l 1 v.2.1 v.1 a) :=
  ∑ s : Fiber.Payload z,
    if (ticket cL cR v i a (Fiber.restore z s)).isSome
    then cell cL cR v d t x m i.val (Fiber.restore z s) else 0

theorem score_none (z : Fiber k l 1 v.2.1 v.1 a) (h : history cL cR v i z = none) :
    score cL cR v i d t x z = 0 := by sorry

theorem score_some (z : Fiber k l 1 v.2.1 v.1 a)
    {G : List (Fin (2^p))} (h : history cL cR v i z = some G) :
    score cL cR v i d t x z = ‖Fiber.read z (rawGroups k l 1 d v G t x)‖^2 := by sorry

theorem score_group (a : Fin (2^p)) :
    ∑ z : Fiber k l 1 v.2.1 v.1 a, score cL cR v i d t x z =
      ∑ E, if (ticket cL cR v i a E).isSome then cell cL cR v d t x m i.val E else 0 := by sorry

theorem score_label (E : Raw p k l) :
    (∑ a, if (ticket cL cR v i a E).isSome then cell cL cR v d t x m i.val E else 0)
      ≤ cell cL cR v d t x m i.val E := by sorry

theorem score_total (hx : Supported m x) :
    (∑ a : Fin (2^p), ∑ z : Fiber k l 1 v.2.1 v.1 a, score cL cR v i d t x z) ≤
      ‖x‖^2 := by sorry

end FourierSchur.ExteriorJoin.Indexed

end
end
