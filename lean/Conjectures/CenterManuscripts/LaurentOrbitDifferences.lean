import Mathlib

/- SPDX-License-Identifier: Apache-2.0
Each forward difference has the factor u - 1, even if its coefficient lies outside R. -/
theorem Conjectures.CenterManuscripts.LaurentOrbitDifferences : (
by
  classical
  exact let orbit := fun {K : Type} [Field K] (R : Subalgebra ℤ K) (U : List (K × K)) (n : ℕ) => (U.map (fun t => t.1 * t.2^n)).sum; let ok := fun {K : Type} [Field K] (R : Subalgebra ℤ K) (U : List (K × K)) => ∀ t ∈ U, t.2 ∈ R ∧ t.1 * (t.2 - 1) ∈ R; ∀ (K : Type) [Field K] (R : Subalgebra ℤ K) (U : List (K × K)), ok R U → orbit R U 0 ∈ R → ∀ n : ℕ, orbit R U n ∈ R
) := by
  classical
  intro orbit ok K inst R U hU h0 n
  have step (m : ℕ) (L : List (K × K)) (h : ok R L) :
      orbit R L (m + 1) - orbit R L m ∈ R := by
    induction L with
    | nil => simp [orbit]
    | cons t L ih =>
      have ht := h t (List.mem_cons_self ..)
      have hr := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
      have hd : t.1 * t.2 ^ (m + 1) - t.1 * t.2 ^ m ∈ R := by
        rw [show t.1 * t.2 ^ (m + 1) - t.1 * t.2 ^ m =
          t.1 * (t.2 - 1) * t.2 ^ m by rw [pow_succ]; ring]
        exact R.mul_mem ht.2 (R.pow_mem ht.1 m)
      simp only [orbit, List.map_cons, List.sum_cons]
      rw [add_sub_add_comm]
      exact R.add_mem hd hr
  induction n with
  | zero => exact h0
  | succ n ih =>
    simpa only [sub_add_cancel] using R.add_mem (step n U hU) ih

