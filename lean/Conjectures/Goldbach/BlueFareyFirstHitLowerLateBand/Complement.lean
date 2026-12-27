import Mathlib

open Finset

namespace Conjectures.Goldbach.BlueFareyComplement

noncomputable def candidates (I : Finset ℕ) (n p : ℕ) : Finset ℕ :=
  by
  classical
  exact I.filter (fun m =>
    Squarefree m ∧ p ∣ n - m ∧
      ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ p < r ∧ p < s ∧ r < s ∧ m = r * s)

theorem sum_le_candidates
    (row I : Finset ℕ) (weight : ℕ → ℝ) {n p : ℕ}
    (hp : 0 < p)
    (hdata : ∀ q ∈ row,
      p * q ≤ n ∧ n - p * q ∈ I ∧ Squarefree (n - p * q) ∧
      ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ p < r ∧ p < s ∧ r < s ∧
        n - p * q = r * s)
    (hw : ∀ m ∈ candidates I n p, 0 ≤ weight m) :
    (∑ q ∈ row, weight (n - p * q)) ≤
      ∑ m ∈ candidates I n p, weight m := by
  classical
  let map : ℕ → ℕ := fun q => n - p * q
  have hinj : Set.InjOn map (row : Set ℕ) := by
    intro q hq q' hq' heq
    have hpq : p * q = p * q' := by
      dsimp [map] at heq
      have hqLe : p * q ≤ n := (hdata q hq).1
      have hq'Le : p * q' ≤ n := (hdata q' hq').1
      omega
    exact Nat.eq_of_mul_eq_mul_left hp hpq
  have hsub : row.image map ⊆ candidates I n p := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
    obtain ⟨hle, hmem, hsq, r, s, hr, hs, hpr, hps, hrs, hfacq⟩ := hdata q hq
    have hdiv : p ∣ n - (n - p * q) := by
      refine ⟨q, ?_⟩
      omega
    rw [candidates]
    exact Finset.mem_filter.mpr
      ⟨hmem, hsq, hdiv, r, s, hr, hs, hpr, hps, hrs, hfacq⟩
  calc
    (∑ q ∈ row, weight (map q))
        = ∑ m ∈ row.image map, weight m :=
          (Finset.sum_image (s := row) (g := map) (f := weight)
            (fun q hq q' hq' heq => hinj hq hq' heq)
          ).symm
    _ ≤ ∑ m ∈ candidates I n p, weight m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun m hm _ => hw m hm)

end Conjectures.Goldbach.BlueFareyComplement
