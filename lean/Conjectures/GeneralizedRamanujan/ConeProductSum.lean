import Mathlib

theorem Conjectures.GeneralizedRamanujan.ConeProductSum : (by
  classical
  exact ∀ (d : ℕ) (a : Fin d → ℕ → ℝ), (∀ i n, 0 ≤ a i n) → (∀ i, Summable (a i)) → Summable (fun x : (Fin d → ℕ) => ∏ i, a i (x i))) := by
  intro d a ha hs
  classical
  refine summable_of_sum_le (c := ∏ i, ∑' j, a i j)
    (fun x => Finset.prod_nonneg (fun i _ => ha i (x i))) ?_
  intro s
  let t : Fin d → Finset ℕ := fun i => s.image (fun x => x i)
  have he : s ⊆ Fintype.piFinset t :=
    fun x hx => Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hx
  calc
    _ ≤ ∑ x ∈ Fintype.piFinset t, ∏ i, a i (x i) :=
      Finset.sum_le_sum_of_subset_of_nonneg he (fun x _ _ => Finset.prod_nonneg (fun i _ => ha i (x i)))
    _ = ∏ i, ∑ j ∈ t i, a i j := (Finset.prod_univ_sum t a).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun j _ => ha i j)
      (fun i _ => (hs i).sum_le_tsum (t i) fun j _ => ha i j)
