import Conjectures.Liuxiv.E6OppositionRootLattice
import Conjectures.Liuxiv.UnipotentOrbitRationality

/-!
# E₆ height-step root combinatorics and exact row supports for Lemma 12.7 eq. (12.34) (Part 3, §12)

Jihao Liu, *Global Langlands reciprocity and functoriality over function fields*,
`liuxiv:2612.0205v2`, Part 3, §12, **Lemma 12.7 Step 6 eq. (12.34) & Step 7 (`E₆`)**,
pp. 157–158 (10-row table).

Reuses `Liuxiv.E6OppositionRootLattice.rootPair` (`T000082`) and
`Liuxiv.UnipotentOrbitRationality.{e6FixedRoots, e6TableRoots, e6OppAct, e6RootHeight}` (`T000134`)
to establish the complete combinatorial root-system skeleton of the 36 positive roots of `E₆`,
the step relation `e6IsStep` / `e6StepSet`, the row-by-row exact support identity
`e6_row_support_exact`, closure (`e6_step_closed`), height reachability (`e6_step_reachable`),
and the orbit partition `36 = 6 + 10 + 2 * 10` (`e6_orbit_coverage`).
-/

namespace Liuxiv.E6HeightStepOrbits

open Liuxiv.E6OppositionRootLattice Liuxiv.UnipotentOrbitRationality

/-- All 36 positive roots of `E₆` in Bourbaki numbering, ordered by height (`1` to `11`). -/
def e6PosRoots : Fin 36 → (Fin 6 → ℕ) := ![
    ![0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 0, 0],
    ![0, 0, 1, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 1, 1, 0],
    ![0, 0, 1, 1, 0, 0],
    ![0, 1, 0, 1, 0, 0],
    ![1, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 1, 1],
    ![0, 0, 1, 1, 1, 0],
    ![0, 1, 0, 1, 1, 0],
    ![0, 1, 1, 1, 0, 0],
    ![1, 0, 1, 1, 0, 0],
    ![0, 0, 1, 1, 1, 1],
    ![0, 1, 0, 1, 1, 1],
    ![0, 1, 1, 1, 1, 0],
    ![1, 0, 1, 1, 1, 0],
    ![1, 1, 1, 1, 0, 0],
    ![0, 1, 1, 1, 1, 1],
    ![0, 1, 1, 2, 1, 0],
    ![1, 0, 1, 1, 1, 1],
    ![1, 1, 1, 1, 1, 0],
    ![0, 1, 1, 2, 1, 1],
    ![1, 1, 1, 1, 1, 1],
    ![1, 1, 1, 2, 1, 0],
    ![0, 1, 1, 2, 2, 1],
    ![1, 1, 1, 2, 1, 1],
    ![1, 1, 2, 2, 1, 0],
    ![1, 1, 1, 2, 2, 1],
    ![1, 1, 2, 2, 1, 1],
    ![1, 1, 2, 2, 2, 1],
    ![1, 1, 2, 3, 2, 1],
    ![1, 2, 2, 3, 2, 1]]

/-- The `β'` column of the 10-row `E₆` table in `liuxiv:2612.0205v2`, p. 158. -/
def e6PrevRoots : Fin 10 → (Fin 6 → ℕ) := ![
    ![1, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0],
    ![1, 0, 1, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0],
    ![0, 1, 1, 1, 0, 0],
    ![1, 0, 1, 1, 0, 0],
    ![1, 1, 1, 1, 0, 0],
    ![1, 1, 1, 1, 1, 0],
    ![1, 1, 1, 2, 1, 0],
    ![1, 1, 2, 2, 1, 0]]

/-- Expected heights of the 36 positive roots of `E₆` (distribution `6/5/5/5/4/3/3/2/1/1/1`). -/
def e6HeightTable : Fin 36 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7,
    8, 8, 9, 10, 11]

/-- Increment the `i`-th simple-root coordinate of `β` by `1`. -/
def e6AddSimple (β : Fin 6 → ℕ) (i : Fin 6) : Fin 6 → ℕ :=
  Function.update β i (β i + 1)

/-- Height-1 root step relation: `β = β' + α_i` for some simple root `α_i` and `(β, β) = 2`. -/
def e6IsStep (β β' : Fin 6 → ℕ) : Prop :=
  ∃ i : Fin 6, β = e6AddSimple β' i ∧ rootPair (fun j => (β j : ℤ)) (fun j => (β j : ℤ)) = 2

/-- Finite set of all `E₆` positive roots obtained from `β'` by adding a single simple root. -/
def e6StepSet (β' : Fin 6 → ℕ) : Finset (Fin 6 → ℕ) :=
  Finset.univ.image (e6AddSimple β') |>.filter
    (fun β => rootPair (fun j => (β j : ℤ)) (fun j => (β j : ℤ)) = 2)

/-- Exact row-by-row root support listed in the 10-row `E₆` table (v2, p. 158). -/
def e6RowSupport : Fin 10 → Finset (Fin 6 → ℕ)
  | ⟨0, _⟩ => {e6TableRoots 0}
  | ⟨1, _⟩ => {e6TableRoots 0, e6TableRoots 1}
  | ⟨2, _⟩ => {e6TableRoots 2}
  | ⟨3, _⟩ => {e6TableRoots 2, e6TableRoots 3, e6FixedRoots 1}
  | ⟨4, _⟩ => {e6TableRoots 4, e6FixedRoots 2}
  | ⟨5, _⟩ => {e6TableRoots 4, e6TableRoots 5}
  | ⟨6, _⟩ => {e6TableRoots 6}
  | ⟨7, _⟩ => {e6TableRoots 7, e6FixedRoots 5}
  | ⟨8, _⟩ => {e6TableRoots 8, e6FixedRoots 6}
  | ⟨9, _⟩ => {e6TableRoots 9}

private theorem e6RootPair_eq_two_dec (β : Fin 6 → ℕ) :
    rootPair (fun j => (β j : ℤ)) (fun j => (β j : ℤ)) =
      2 * ((β 0 : ℤ) * β 0 + (β 1 : ℤ) * β 1 + (β 2 : ℤ) * β 2 +
           (β 3 : ℤ) * β 3 + (β 4 : ℤ) * β 4 + (β 5 : ℤ) * β 5) -
      2 * ((β 0 : ℤ) * β 2 + (β 1 : ℤ) * β 3 + (β 2 : ℤ) * β 3 +
           (β 3 : ℤ) * β 4 + (β 4 : ℤ) * β 5) := by
  simp [rootPair, cartanE6, dotProduct, Matrix.mulVec, Fin.sum_univ_six]
  ring

/-- The 36 entries of `e6PosRoots` are pairwise distinct. -/
theorem e6PosRoots_injective : Function.Injective e6PosRoots := by
  intro i j hij
  revert i j hij
  decide

/-- Each `e6PosRoots s` has height equal to `e6HeightTable s`. -/
theorem e6PosRoots_heights (s : Fin 36) : e6RootHeight (e6PosRoots s) = e6HeightTable s := by
  revert s
  decide

/-- Every positive root in `e6PosRoots` has squared length `2` under `rootPair`. -/
theorem e6PosRoots_pair_self (s : Fin 36) :
    rootPair (fun i => (e6PosRoots s i : ℤ)) (fun i => (e6PosRoots s i : ℤ)) = 2 := by
  rw [e6RootPair_eq_two_dec]
  revert s
  decide

/-- Row-by-row exact support identity for the 10-row `E₆` table (v2, p. 158):
`e6StepSet (e6PrevRoots r) = e6RowSupport r` for all `r : Fin 10`. -/
theorem e6_row_support_exact (r : Fin 10) : e6StepSet (e6PrevRoots r) = e6RowSupport r := by
  fin_cases r <;> decide

/-- For each row `r : Fin 10`, `e6TableRoots r` is a valid height-1 step from `e6PrevRoots r`. -/
theorem e6_table_root_is_step (r : Fin 10) : e6IsStep (e6TableRoots r) (e6PrevRoots r) := by
  have hmem : e6TableRoots r ∈ e6StepSet (e6PrevRoots r) := by
    rw [e6_row_support_exact r]
    fin_cases r <;> simp [e6RowSupport]
  simp only [e6StepSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hmem
  rcases hmem with ⟨⟨i, hi⟩, hpair⟩
  exact ⟨i, hi.symm, hpair⟩

/-- Closure of `e6PosRoots` under height-1 root steps: for ANY `β : Fin 6 → ℕ`, if
`e6IsStep β (e6PosRoots s)` then `β = e6PosRoots t` for some `t : Fin 36`. -/
theorem e6_step_closed (s : Fin 36) (β : Fin 6 → ℕ) (h : e6IsStep β (e6PosRoots s)) :
    ∃ t : Fin 36, β = e6PosRoots t := by
  rcases h with ⟨i, rfl, hpair⟩
  rw [e6RootPair_eq_two_dec] at hpair
  have hdec : ∀ (s : Fin 36) (i : Fin 6),
      2 * (((e6AddSimple (e6PosRoots s) i 0 : ℤ) * e6AddSimple (e6PosRoots s) i 0 +
            (e6AddSimple (e6PosRoots s) i 1 : ℤ) * e6AddSimple (e6PosRoots s) i 1 +
            (e6AddSimple (e6PosRoots s) i 2 : ℤ) * e6AddSimple (e6PosRoots s) i 2 +
            (e6AddSimple (e6PosRoots s) i 3 : ℤ) * e6AddSimple (e6PosRoots s) i 3 +
            (e6AddSimple (e6PosRoots s) i 4 : ℤ) * e6AddSimple (e6PosRoots s) i 4 +
            (e6AddSimple (e6PosRoots s) i 5 : ℤ) * e6AddSimple (e6PosRoots s) i 5)) -
      2 * (((e6AddSimple (e6PosRoots s) i 0 : ℤ) * e6AddSimple (e6PosRoots s) i 2 +
            (e6AddSimple (e6PosRoots s) i 1 : ℤ) * e6AddSimple (e6PosRoots s) i 3 +
            (e6AddSimple (e6PosRoots s) i 2 : ℤ) * e6AddSimple (e6PosRoots s) i 3 +
            (e6AddSimple (e6PosRoots s) i 3 : ℤ) * e6AddSimple (e6PosRoots s) i 4 +
            (e6AddSimple (e6PosRoots s) i 4 : ℤ) * e6AddSimple (e6PosRoots s) i 5)) = 2 →
      ∃ t : Fin 36, e6AddSimple (e6PosRoots s) i = e6PosRoots t := by
    decide
  exact hdec s i hpair

/-- Height reachability: every positive root of height `≥ 2` is a height-1 step from a positive
root of height one less. -/
theorem e6_step_reachable (s : Fin 36) (hgt : 2 ≤ e6RootHeight (e6PosRoots s)) :
    ∃ s' : Fin 36, e6IsStep (e6PosRoots s) (e6PosRoots s') ∧
      e6RootHeight (e6PosRoots s') + 1 = e6RootHeight (e6PosRoots s) := by
  have hdec : ∀ s : Fin 36, 2 ≤ e6RootHeight (e6PosRoots s) →
      ∃ s' : Fin 36, (∃ i : Fin 6, e6PosRoots s = e6AddSimple (e6PosRoots s') i) ∧
        e6RootHeight (e6PosRoots s') + 1 = e6RootHeight (e6PosRoots s) := by
    decide
  obtain ⟨s', ⟨i, hi⟩, hh⟩ := hdec s hgt
  exact ⟨s', ⟨i, hi, e6PosRoots_pair_self s⟩, hh⟩

/-- The 10 table roots and 10 opposition-fixed roots are pairwise disjoint. -/
theorem e6_table_roots_ne_fixed (r t : Fin 10) : e6TableRoots r ≠ e6FixedRoots t := by
  revert r t
  decide

/-- Orbit coverage of all 36 positive roots of `E₆` (`36 = 6 + 10 + 2 * 10`): every positive root
is either a simple root (height `1`), one of the 10 fixed roots `e6FixedRoots`, or one of the
10 table roots `e6TableRoots` or its opposition image under `e6OppAct`. -/
theorem e6_orbit_coverage (s : Fin 36) :
    e6RootHeight (e6PosRoots s) = 1 ∨
    (∃ t : Fin 10, e6PosRoots s = e6FixedRoots t) ∨
    (∃ t : Fin 10, e6PosRoots s = e6TableRoots t ∨ e6PosRoots s = e6OppAct (e6TableRoots t)) := by
  revert s
  decide

end Liuxiv.E6HeightStepOrbits
