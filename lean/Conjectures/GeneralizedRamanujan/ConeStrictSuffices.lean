import Mathlib

theorem Conjectures.GeneralizedRamanujan.ConeStrictSuffices : (by
  classical
  exact ∀ (d m : ℕ) (c : Fin m → ℂ) (k : Fin m → Fin d → ℕ) (z : Fin m → Fin d → ℂ), (∀ j i, ‖z j i‖ < 1) → Summable (fun x : (Fin d → ℕ) => ‖∑ j, c j * ∏ i, (x i:ℂ)^(k j i)*(z j i)^(x i)‖^2)) := by
  -- Use our product-of-sums argument, then restrict a product series to its diagonal.
  have box : ∀ (d : ℕ) (a : Fin d → ℕ → ℝ), (∀ i n, 0 ≤ a i n) → (∀ i, Summable (a i)) → Summable (fun x : (Fin d → ℕ) => ∏ i, a i (x i)) := by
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
  intro d m c k z hz
  let u (j : Fin m) (x : Fin d → ℕ) := c j * ∏ i, (x i:ℂ)^(k j i)*(z j i)^(x i)
  have hu (j : Fin m) : Summable (fun x => ‖u j x‖) := by
    let a (i : Fin d) (n : ℕ) := ‖(n:ℂ)^(k j i)*(z j i)^n‖
    have hb := box d a (fun _ _ => norm_nonneg _) (fun i =>
      summable_norm_pow_mul_geometric_of_norm_lt_one (k j i) (hz j i))
    simpa only [u, norm_mul, norm_prod, a] using hb.mul_left ‖c j‖
  have hs : Summable (fun x => ‖∑ j, u j x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => norm_sum_le _ (fun j => u j x))
      (summable_sum (f := fun j x => ‖u j x‖) (fun j _ => hu j))
  let F := fun x => ‖∑ j, u j x‖
  have hf : Summable F := hs
  have hn : ∀ x, 0 ≤ F x := fun _ => norm_nonneg _
  change Summable (fun x => F x ^ 2)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (hf.mul_left (∑' x, F x))
  intro x
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (hf.le_tsum x (fun j _ => hn j)) (hn x)
