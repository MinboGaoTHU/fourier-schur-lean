import Reference.ExteriorPowers.ExteriorFlowOrbitCharge
import Reference.MatrixMultiplication.Tables
import Reference.Workspace.Rate

-- Main Bundle Count One
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One plane requires no sorter

There are only two labels. The extra factor of two for a coherent
superposition is absorbed by the guard bit in the binary clock.
-/
set_option autoImplicit false
set_option maxHeartbeats 246000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainCount.Binary

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open SmallUniform (mdDriver nplus nprod)
open LinearOccupationSort (bits)
open LinearOccupationParallel (Labels valid)
open GridFlagAux (branch turn)
open ExactThree (ket zeroBits)
open ElementarySize (IsPolynomial)
open Control (flat place)
open scoped Classical LinearOccupationSort

abbrev tray (z : ℕ) := 1 * mdDriver.aux (precision z)
abbrev bin (z : ℕ) := 1 * mdDriver.spare (precision z)
abbrev singleScratch (z : ℕ) := tray z + bin z
abbrev singleWidth (z : ℕ) := 1 * planeWidth (precision z) + singleScratch z + 1 * bits 1

def single (z : ℕ) : Circuit (singleWidth z) :=
  place (CountAssembly.layout (1*planeWidth (precision z)) (1*bits 1) (flat (tray z) (bin z)))
    (mdDriver.draw (by decide : 0<1) (two_precision z)) ++
  place (CountAssembly.layout (1*planeWidth (precision z)) (1*bits 1) (turn (flat (tray z) (bin z))))
    (mdDriver.dump (by decide : 0<1) (two_precision z))

theorem single_fit (z : ℕ) : bits 1 ≤ precision z + 1 := by sorry

theorem tray_fast : Fast tray := by sorry

theorem bin_fast : Fast bin := by sorry

theorem single_fast : Fast singleWidth := by sorry

theorem single_generated : Uniform parameters singleWidth single := by sorry

theorem single_allowance (z : ℕ) :
    OccupationPreparation.Fits (precision z) (2^bits 1) ∧
      40*OccupationPreparation.step (precision z)^2*(2:ℝ)^bits 1 ≤ 1/2 ∧
      totalErr 1 (precision z) ≤ 1 ∧
      2 * LinearOccupationParallel.error 1 (precision z) + totalErr 1 (precision z) ≤
        (denominator z:ℝ)⁻¹ := by sorry

attribute [local irreducible] mdDriver precision denominator
set_option maxHeartbeats 78000 in
theorem single_prepare_for (D : MainCount.Driver) (κ : ℕ) (hk : 2 ≤ κ)
    (hf : OccupationPreparation.Fits κ (2^bits 1)) (S : Finset (Labels 1)) (hv : ∀ x ∈ S, valid x) (α : Labels 1 → ℂ) :
    ‖run (D.draw (by decide : 0<1) hk)
        (∑ x ∈ S, α x • branch (MainCount.label x)
          (ket (zeroBits (1*planeWidth κ+1*D.aux κ)))) -
      ∑ x ∈ S, α x • branch (MainCount.label x)
          (clean (1*planeWidth κ) (1*D.aux κ) (MainCount.output κ x))‖ ≤
      2 * LinearOccupationParallel.error 1 κ * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by sorry

set_option maxHeartbeats 44000 in
theorem single_prepare (z : ℕ) (S : Finset (Labels 1)) (hv : ∀ x ∈ S, valid x) (α : Labels 1 → ℂ) :
    ‖run (mdDriver.draw (by decide : 0<1) (two_precision z))
        (∑ x ∈ S, α x • branch (MainCount.label x)
          (ket (zeroBits (1*planeWidth (precision z)+1*mdDriver.aux (precision z))))) -
      ∑ x ∈ S, α x • branch (MainCount.label x)
          (clean (1*planeWidth (precision z)) (1*mdDriver.aux (precision z)) (MainCount.output (precision z) x))‖ ≤
      2 * LinearOccupationParallel.error 1 (precision z) * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by sorry

def singleWith (D : MainCount.Driver) (z : ℕ) : Circuit (1 * planeWidth (precision z) + (1*D.aux (precision z) + 1*D.spare (precision z)) + 1 * bits 1) :=
  place (CountAssembly.layout (1*planeWidth (precision z)) (1*bits 1) (flat (1*D.aux (precision z)) (1*D.spare (precision z))))
    (D.draw (by decide : 0<1) (two_precision z)) ++
  place (CountAssembly.layout (1*planeWidth (precision z)) (1*bits 1) (turn (flat (1*D.aux (precision z)) (1*D.spare (precision z)))))
    (D.dump (by decide : 0<1) (two_precision z))

theorem single_coherent_for (D : MainCount.Driver) (z : ℕ)
    (C : Circuit (1 * planeWidth (precision z) + (1*D.aux (precision z) + 1*D.spare (precision z)) + 1 * bits 1))
    (hc : singleWith D z = C) (S : Finset (Labels 1)) (hv : ∀ x ∈ S, valid x) (α : Labels 1 → ℂ) :
    ‖run C
      (∑ x ∈ S, α x • branch (MainCount.label x)
        (ket (zeroBits (1*planeWidth (precision z)+(1*D.aux (precision z) + 1*D.spare (precision z)))))) -
      branch (zeroBits (1*bits 1))
        (clean (1*planeWidth (precision z)) ((1*D.aux (precision z) + 1*D.spare (precision z))) (sampled (precision z) S α))‖ ≤
      (denominator z:ℝ)⁻¹ * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by sorry

set_option maxHeartbeats 20000 in
theorem single_ident (z : ℕ) : singleWith mdDriver z = single z := by sorry

set_option maxHeartbeats 22000 in
theorem single_coherent (z : ℕ) (S : Finset (Labels 1)) (hv : ∀ x ∈ S, valid x) (α : Labels 1 → ℂ) :
    ‖@run (1 * planeWidth (precision z) + (1*mdDriver.aux (precision z) + 1*mdDriver.spare (precision z)) + 1 * bits 1) (single z)
      (∑ x ∈ S, α x • branch (MainCount.label x)
        (ket (zeroBits (1*planeWidth (precision z)+(1*mdDriver.aux (precision z)+1*mdDriver.spare (precision z)))))) -
      branch (zeroBits (1*bits 1))
        (clean (1*planeWidth (precision z)) (1*mdDriver.aux (precision z)+1*mdDriver.spare (precision z)) (sampled (precision z) S α))‖ ≤
      (denominator z:ℝ)⁻¹ * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by sorry

def oneFee (k : ℕ) :=
  4*k + 2*mdDriver.fee k + 1 + 2*((k+2)*8*mdDriver.fee k+2+(mdDriver.fee k+2))

theorem oneFee_poly : IsPolynomial oneFee := by sorry

theorem single_cost (z : ℕ) :
    singleWidth z + (single z).length + (dagger (single z)).length ≤ oneFee (precision z) := by sorry

end FourierSchur.MainCount.Binary

end
end

-- Main Bundle Count Full
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # All mode counts on one binary tape

Input z = pair m (q-1) requests m planes at error 1/q. The zero case
prints no gates. One mode needs no sorting. All other sizes use the
reversible sorter and its inverse.
-/
set_option autoImplicit false
set_option maxHeartbeats 241000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.MainCount.Binary

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_eq nat_le)
open SmallEraseTM (parameters)
open LinearOccupationSort (bits)
open LinearOccupationParallel (Labels valid)
open GridFlagAux (branch)
open ExactThree (ket zeroBits)
open ElementarySize (IsPolynomial)
open Control (place)
open Select (Program Generated)
open scoped Classical LinearOccupationSort

def large (z : ℕ) : Program := ⟨total z,circuit z⟩
def singleProgram (z : ℕ) : Program := ⟨singleWidth z,single z⟩
def zeroMode (z : ℕ) : Bool := decide (z.unpair.1 = 0)
def oneMode (z : ℕ) : Bool := decide (z.unpair.1 = 1)
def dispatch := Select.choose zeroMode (fun _ => ⟨0,[]⟩)
  (Select.choose oneMode singleProgram (fun z => large (adjust z)))

theorem zeroMode_fast : Fast zeroMode := by sorry

theorem oneMode_fast : Fast oneMode := by sorry

theorem dispatch_fast : Fast (fun i => (dispatch i).1) := by sorry

theorem dispatch_forward : Generated dispatch := by sorry

theorem dispatch_inverse : Uniform parameters (fun z => (dispatch z).1)
    (fun z => dagger (dispatch z).2) := by sorry

abbrev ports (m k t : ℕ) := m * planeWidth k + t + m * bits m

def start {m : ℕ} (k t : ℕ) (S : Finset (Labels m)) (α : Labels m → ℂ) : Space (ports m k t) :=
  ∑ x ∈ S, α x • branch (MainCount.label x) (ket (zeroBits (m*planeWidth k+t)))

def finish {m : ℕ} (k t : ℕ) (S : Finset (Labels m)) (α : Labels m → ℂ) : Space (ports m k t) :=
  branch (zeroBits (m*bits m)) (clean (m*planeWidth k) t (sampled k S α))

def Converts (m q k : ℕ) (T : Program) : Prop :=
  ∃ t, ∃ C : Circuit (ports m k t), T = ⟨ports m k t,C⟩ ∧
    ∀ S : Finset (Labels m), (∀ x ∈ S, valid x) → ∀ α : Labels m → ℂ,
      ‖run C (start k t S α) - finish k t S α‖ ≤
        (q:ℝ)⁻¹ * Real.sqrt (∑ x ∈ S, ‖α x‖^2)

theorem empty_output (k : ℕ) (x : Labels 0) :
    MainCount.output k x = ket (zeroBits (0 * planeWidth k)) := by sorry

theorem empty_converts (q k : ℕ) : Converts 0 q k ⟨0,[]⟩ := by sorry

def chosen (z : ℕ) := if 2 ≤ z.unpair.1 then precision (adjust z) else precision z

theorem chosen_small : Small chosen := by sorry

theorem chosen_bounds (z : ℕ) :
    2 ≤ chosen z ∧ chosen z ≤ 256*(2*(parameters.encode z).length+4)+2 := by sorry

theorem converts_mk (m q k t : ℕ) (C : Circuit (m * planeWidth k + t + m * bits m))
    (hc : ∀ S : Finset (Labels m), (∀ x ∈ S, valid x) → ∀ α : Labels m → ℂ,
      ‖run C (∑ x ∈ S, α x • branch (MainCount.label x) (ket (zeroBits (m*planeWidth k+t)))) -
        branch (zeroBits (m*bits m)) (clean (m*planeWidth k) t (sampled k S α))‖ ≤
        (q:ℝ)⁻¹ * Real.sqrt (∑ x ∈ S, ‖α x‖^2)) : Converts m q k ⟨_,C⟩ := by sorry

attribute [local irreducible] Model.run single SmallUniform.mdDriver
theorem dispatch_run (z : ℕ) :
    Converts z.unpair.1 (denominator z) (chosen z) (dispatch z) := by sorry

theorem reference_run {m q k : ℕ} {T : Program} (h : Converts m q k T) :
    ∃ t, ∃ C : Circuit (ports m k t), T = ⟨ports m k t,C⟩ ∧
    ∀ S : Finset (Labels m), (∀ x ∈ S, valid x) →
      ∀ {n r : ℕ} (e : Model.Layout n (ports m k t) r) (v : Bits r → Labels m → ℂ),
        let x := (split e).symm (WithLp.toLp 2 (fun j => start k t S (v j)))
        let y := (split e).symm (WithLp.toLp 2 (fun j => finish k t S (v j)))
        let ε := (q:ℝ)⁻¹ * Real.sqrt (∑ j, ∑ i ∈ S, ‖v j i‖^2)
        ‖run (place e C) x - y‖ ≤ ε ∧ ‖run (dagger (place e C)) y - x‖ ≤ ε := by sorry

def bill (C : Program) := C.1 + C.2.length + (dagger C.2).length

theorem dispatch_cost :
    ∃ P, IsPolynomial P ∧ ∀ z, bill (dispatch z) ≤ z.unpair.1 * P (parameters.encode z).length := by sorry

theorem all_sizes (m q : ℕ) (hq : 1 ≤ q) :
    Converts m q (chosen (Nat.pair m (q-1))) (dispatch (Nat.pair m (q-1))) := by sorry

theorem normalized_run {m q k : ℕ} {D : Program} (h : Converts m q k D) :
      ∃ t, ∃ C : Circuit (ports m k t), D = ⟨ports m k t,C⟩ ∧
      ∀ S : Finset (Labels m), (∀ x ∈ S, valid x) → ∀ α : Labels m → ℂ,
        ‖start k t S α‖ = 1 →
        ‖run C (start k t S α) - finish k t S α‖ ≤ (q:ℝ)⁻¹ ∧
        ‖run (dagger C) (finish k t S α) - start k t S α‖ ≤ (q:ℝ)⁻¹ := by sorry

theorem uniform_count :
    Fast (fun z => (dispatch z).1) ∧
    Uniform parameters (fun z => (dispatch z).1) (fun z => (dispatch z).2) ∧
    Uniform parameters (fun z => (dispatch z).1) (fun z => dagger (dispatch z).2) ∧
    ∃ P, IsPolynomial P ∧
      (∀ z, bill (dispatch z) ≤ z.unpair.1 * P (parameters.encode z).length) ∧
      ∀ m q : ℕ, 1 ≤ q →
      let z := Nat.pair m (q-1)
      let k := chosen z
      ∃ t, ∃ C : Circuit (ports m k t), dispatch z = ⟨ports m k t,C⟩ ∧
      ∀ S : Finset (Labels m), (∀ x ∈ S, valid x) → ∀ α : Labels m → ℂ,
        ‖start k t S α‖ = 1 →
        ‖run C (start k t S α) - finish k t S α‖ ≤ (q:ℝ)⁻¹ ∧
        ‖run (dagger C) (finish k t S α) - start k t S α‖ ≤ (q:ℝ)⁻¹ := by sorry

end FourierSchur.MainCount.Binary

end
end

-- Main Horner Packed Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common binary interface to both complete count circuits. On invalid
grid requests only, the grid level is raised just enough to store the
maximum occupation number. This keeps the printer total. -/
set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 6550
noncomputable section
namespace FourierSchur.MainHorner.PackedGrid

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM SmallUniform
open SmallEraseTM (parameters)
open MainShear (Family)
open LinearOccupationSort (bits)
open MainShearEnd (modes modes_fast size_pos widthAll scratch circuit circuit_print extra)
open FiniteGrid (key order word level point order_pos word_pos level_two point_le unpack)
variable {τ : ℝ} {n p κ d : ℕ} {f e : ℕ → ℕ}

def adjust (n κ : ℕ) := κ + (bits (modes n) - 1 - κ)

theorem adjust_ge (n κ : ℕ) : κ ≤ adjust n κ := by sorry

theorem adjust_fit (n κ : ℕ) : bits (modes n) ≤ adjust n κ + 1 := by sorry

theorem adjust_eq (h : bits (modes n) ≤ κ + 1) : adjust n κ = κ := by sorry

theorem usable (n : ℕ) (hk : 2 ≤ κ) : 2 ≤ adjust n κ := by sorry

theorem adjust_small (hf : Fast f) (he : Small e) :
    Small (fun i => adjust (f i) (e i)) := by sorry

variable (F : Family τ)

def first (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) : Σ N, Circuit N :=
  ⟨_,circuit F mdDriver hn hp hk d⟩

def second (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) : Σ N, Circuit N :=
  ⟨_,Supplied.packed F mdDriver hn hp hk d⟩

def emit (i : ℕ) :=
  first F (order_pos i) (word_pos i) (usable (order i) (level_two i)) (point i)

def direct (i : ℕ) :=
  second F (order_pos i) (word_pos i) (usable (order i) (level_two i)) (point i)

theorem requested (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (hd : d ≤ p)
    (hv : bits (modes n) ≤ κ+1) :
    emit F (key n p κ d) = first F hn hp hk d ∧
    direct F (key n p κ d) = second F hn hp hk d := by sorry

theorem transfer_lower {k p n m : ℕ} {u v : Circuit n} {c d : Circuit m}
    (h : p ≤ u.length) (e : c.length = k+v.length) (hu : u=v) (hc : c=d) :
    p ≤ d.length := by sorry

attribute [local irreducible] mdDriver codec
theorem pair_capacity (k : ℕ) (v : Σ n, Circuit n) {w : ℕ} (c : Circuit w)
    (e : v = ⟨w,c⟩) (h : k ≤ c.length) : k ≤ v.2.length := by sorry

set_option maxHeartbeats 22000 in
theorem first_capacity_for (D : MainCount.Driver) (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) :
    max p κ ≤ (circuit F D hn hp hk d).length := by sorry

set_option maxHeartbeats 22000 in
theorem first_capacity (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) :
    max p κ ≤ (first F hn hp hk d).2.length := by sorry

set_option maxHeartbeats 22000 in
theorem second_capacity_for (D : MainCount.Driver) (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) :
    max p κ ≤ (Supplied.packed F D hn hp hk d).length := by sorry

set_option maxHeartbeats 22000 in
theorem second_capacity (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) :
    max p κ ≤ (second F hn hp hk d).2.length := by sorry

theorem emit_print : Uniform parameters (fun i => (emit F i).1) (fun i => (emit F i).2) := by sorry

theorem direct_print : Uniform parameters (fun i => (direct F i).1) (fun i => (direct F i).2) := by sorry

end FourierSchur.MainHorner.PackedGrid

end
end

-- Main Bundle Count Square
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Square occupation arrays at their actual binary addresses

The coordinate order is the one in the finite occupation space. The
packed words of the generated circuit are read at the corresponding
addresses, including both endpoints of the signed representation.
-/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainCount.Binary

open Model Control
open LinearOccupationSort (bits)
open GridFlagAux (branch)
open ExactThree (ket zeroBits)
open CountEncoding (Occ Coord order register allLabels register_inj all_valid)
open ShearCells (Code boxC)
open scoped Classical LinearOccupationSort
variable {a k t : ℕ}

def squareAddress (a k : ℕ) :
    Code (2^(2*k)) (Coord a) ≃ Bits (a^2 * planeWidth k) :=
  (Equiv.arrowCongr (order a).symm (Equiv.refl _)).trans (address (a^2) k)

def squareImage (k : ℕ) (α : Occ a → ℂ) : Space (a^2 * planeWidth k) :=
  ∑ u, α u • MainCount.output k (register u)

theorem square_cell (u : Occ a) (j : Code (2^(2*k)) (Coord a)) :
    MainCount.output k (register u) (squareAddress a k j) = CountCells.many u.val j := by sorry

theorem square_integral (α : Occ a → ℂ) (j : Code (2^(2*k)) (Coord a)) :
    squareImage k α (squareAddress a k j) =
      CellPermutation.sample (Grid.spacing (2^(2*k)) ^ (a^2)) (boxC j) (CountFull.wave α) := by sorry

def squareInput (k t : ℕ) (α : Occ a → ℂ) : Space (ports (a^2) k t) :=
  ∑ u, α u • branch (MainCount.label (register u)) (ket (zeroBits (a^2 * planeWidth k+t)))

def squareOutput (k t : ℕ) (α : Occ a → ℂ) : Space (ports (a^2) k t) :=
  branch (zeroBits (a^2 * bits (a^2))) (clean (a^2 * planeWidth k) t (squareImage k α))

theorem square_norm (k t : ℕ) (α : Occ a → ℂ) :
    ‖squareInput k t α‖ = Real.sqrt (∑ u, ‖α u‖^2) := by sorry

attribute [local irreducible] Model.run chosen dispatch
theorem square_request (a q : ℕ) (hq : 1 ≤ q) :
    let z := Nat.pair (a^2) (q-1)
    let d := chosen z
    ∃ t, ∃ C : Circuit (ports (a^2) d t), dispatch z = ⟨ports (a^2) d t,C⟩ ∧
    ∀ α : Occ a → ℂ, ‖run C (squareInput d t α) - squareOutput d t α‖ ≤
      (q:ℝ)⁻¹ * Real.sqrt (∑ u, ‖α u‖^2) := by sorry

theorem square_reference (a q : ℕ) (hq : 1 ≤ q) :
    let z := Nat.pair (a^2) (q-1)
    let d := chosen z
    ∃ t, ∃ C : Circuit (ports (a^2) d t), dispatch z = ⟨ports (a^2) d t,C⟩ ∧
    ∀ {n r : ℕ} (e : Model.Layout n (ports (a^2) d t) r) (v : Bits r → Occ a → ℂ),
      let x := (split e).symm (WithLp.toLp 2 (fun j => squareInput d t (v j)))
      let y := (split e).symm (WithLp.toLp 2 (fun j => squareOutput d t (v j)))
      let ε := (q:ℝ)⁻¹ * Real.sqrt (∑ j, ∑ u, ‖v j u‖^2)
      ‖run (place e C) x - y‖ ≤ ε ∧ ‖run (dagger (place e C)) y - x‖ ≤ ε := by sorry

theorem square_exponential {A c : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c) :
    ∃ P, ElementarySize.IsPolynomial P ∧ ∀ (a : ℕ) (L : ℝ), 1 ≤ L → (a:ℝ) ≤ Real.exp (c*L) →
      let z := ask a A L
      let d := chosen z
      2 ≤ d ∧ d ≤ (1024 * rate A c + 1026) * ⌈L⌉₊ ∧
      bill (dispatch z) ≤ a^2 * P ⌈L⌉₊ ∧
      ∃ t, ∃ C : Circuit (ports (a^2) d t), dispatch z = ⟨ports (a^2) d t,C⟩ ∧
      ∀ {n r : ℕ} (e : Model.Layout n (ports (a^2) d t) r) (v : Bits r → Occ a → ℂ),
        let x := (split e).symm (WithLp.toLp 2 (fun j => squareInput d t (v j)))
        let y := (split e).symm (WithLp.toLp 2 (fun j => squareOutput d t (v j)))
        let ε := Real.exp (-A*L) * Real.sqrt (∑ j, ∑ u, ‖v j u‖^2)
        ‖run (place e C) x - y‖ ≤ ε ∧ ‖run (dagger (place e C)) y - x‖ ≤ ε := by sorry

end FourierSchur.MainCount.Binary

end
end

-- Main Horner Packed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! E.3 with occupation and vacuum preparation, for both input formats.
The two gate families and their inverses are generated on the same four
binary fields as the underlying finite grid permutations. -/
set_option autoImplicit false
set_option maxHeartbeats 199000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.MainHorner.PackedGrid

open Model Model.Generation SmallUniform
open SmallEraseTM (parameters)
open MainShear (Family)
open MainShearEnd (widthAll encode modes scratch extra bits_fit)
open LinearOccupationSort (bits)
open ElementarySize (IsPolynomial)
open ShearGatesWords (Block)
open ShearGatesNumbers (Mat)
open ShearGatesBudget (parameter)
open ShearGatesDecode (lift)
open ShearEndJoint (State operator)
open ShearEndEncoder (threshold)
open FiniteGrid (key)
open scoped Classical ShearGatesPhysical
variable {n p κ d : ℕ} {τ : ℝ}

def Generates (C : ℕ → Σ N, Circuit N) : Prop :=
    Uniform parameters (fun i => (C i).1) (fun i => (C i).2) ∧
    Uniform parameters (fun i => (C i).1) (fun i => dagger (C i).2)

def Bill (τ : ℝ) (n p κ : ℕ) (P : ℕ → ℕ) (C : Σ N, Circuit N) : Prop :=
  let B := (n:ℝ)^τ * (P (parameter n p κ):ℝ)
  ((C.1+C.2.length:ℕ):ℝ) ≤ B ∧ ((C.1+(dagger C.2).length:ℕ):ℝ) ≤ B

def ActionWith (D : MainCount.Driver) (κ : ℕ) (valid : Block n p → Mat n → Prop) (C : Σ N, Circuit N) : Prop :=
  ∃ a : ℕ, ∃ c : Circuit (widthAll n p κ (scratch D n κ) + a), C = ⟨_,c⟩ ∧
    ∀ (R : Type) [Fintype R] (l : ℕ), l ≤ n^2 →
    ∀ (A b L : ℝ), 0 ≤ A → 1 ≤ L → (n:ℝ) ≤ Real.exp (b*L) → threshold A b * L ≤ (κ:ℝ) →
    ∀ (U : Block n p → Mat n) (v : State R n p l), ‖v‖ = 1 →
      (∀ r j, v r j ≠ 0 → valid j (U j)) →
      let E (w : State R n p l) := encode κ (scratch D n κ) a w
      ‖E v‖ = 1 ∧ ‖E (operator U v)‖ = 1 ∧
        ‖lift c (E v) - E (operator U v)‖ ≤ Real.exp (-A*L) ∧
        ‖lift (dagger c) (E (operator U v)) - E v‖ ≤ Real.exp (-A*L)

attribute [local irreducible] MainShearEnd.circuit MainShearEnd.encode Model.dagger ShearGatesDecode.lift Control.place SmallUniform.lowerFlat MainCount.Driver.encode Supplied.packed
theorem first_action (F : Family τ) (D : MainCount.Driver) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    ActionWith (n:=n) (p:=p) D κ (ShearGates.Hamiltonian d) ⟨_,MainShearEnd.circuit F D hn hp hk d⟩ := by sorry

theorem second_action (F : Family τ) (D : MainCount.Driver) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    ActionWith (n:=n) (p:=p) D κ (ShearGates.Supplied κ d) ⟨_,Supplied.packed F D hn hp hk d⟩ := by sorry

def Action (κ : ℕ) (valid : Block n p → Mat n → Prop) (C : Σ N, Circuit N) : Prop :=
  ∃ a : ℕ, ∃ c : Circuit (widthAll n p κ (scratch mdDriver n κ) + a), C = ⟨_,c⟩ ∧
    ∀ (R : Type) [Fintype R] (l : ℕ), l ≤ n^2 →
    ∀ (A b L : ℝ), 0 ≤ A → 1 ≤ L → (n:ℝ) ≤ Real.exp (b*L) → threshold A b * L ≤ (κ:ℝ) →
    ∀ (U : Block n p → Mat n) (v : State R n p l), ‖v‖ = 1 →
      (∀ r j, v r j ≠ 0 → valid j (U j)) →
      let E (w : State R n p l) := encode κ (scratch mdDriver n κ) a w
      ‖E v‖ = 1 ∧ ‖E (operator U v)‖ = 1 ∧
        ‖lift c (E v) - E (operator U v)‖ ≤ Real.exp (-A*L) ∧
        ‖lift (dagger c) (E (operator U v)) - E v‖ ≤ Real.exp (-A*L)

def Physical (τ : ℝ) (C D : ℕ → Σ N, Circuit N) : Prop :=
  Generates C ∧ Generates D ∧
  ∃ P Q : ℕ → ℕ, IsPolynomial P ∧ IsPolynomial Q ∧
    ∀ n p κ d : ℕ, 0 < n → 0 < p → 2 ≤ κ → d ≤ p → bits (modes n) ≤ κ + 1 →
      let i := key n p κ d
      Bill τ n p κ P (C i) ∧ Bill τ n p κ Q (D i) ∧
        Action (n:=n) (p:=p) κ (ShearGates.Hamiltonian d) (C i) ∧
        Action (n:=n) (p:=p) κ (ShearGates.Supplied κ d) (D i)

theorem physical (F : Family τ) (hτ : Rank.omega < τ) : Physical τ (emit F) (direct F) := by sorry

theorem at_threshold {C D : ℕ → Σ N, Circuit N} (h : Physical τ C D)
    (hn : 0 < n) (hp : 0 < p) (hd : d ≤ p) {A b L : ℝ}
    (hA : 0 ≤ A) (hL : 1 ≤ L) (ha : (n:ℝ) ≤ Real.exp (b*L))
    (hκ : threshold A b * L ≤ (κ:ℝ)) :
    let i := key n p κ d
    Action (n:=n) (p:=p) κ (ShearGates.Hamiltonian d) (C i) ∧
      Action (n:=n) (p:=p) κ (ShearGates.Supplied κ d) (D i) := by sorry

theorem uniform_E_3 (hτ : Rank.omega < τ) :
    ∃ C D : ℕ → Σ N, Circuit N, Physical τ C D := by sorry

theorem numerical_E_3 (k : ℕ) (hk : 0 < k) :
    let F := Tables.rational (p:=9*k+1) (q:=4*k) (by positivity) (Tables.exponent_gt hk) le_rfl
    Physical (Tables.exponent k) (emit F) (direct F) := by sorry

end FourierSchur.MainHorner.PackedGrid

end
end
