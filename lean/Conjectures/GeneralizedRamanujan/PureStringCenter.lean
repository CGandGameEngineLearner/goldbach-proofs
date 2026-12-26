import Mathlib

theorem Conjectures.GeneralizedRamanujan.PureStringCenter : (by
  classical
  exact ∀ (n : ℕ) (u : ℂ) (r : ℝ), ‖u‖=1 → 0 < r → ‖∏ i ∈ Finset.range (n+1), (u*((r:ℂ)^((2:ℤ)*i-n)))‖=1) := by
  intro n u r hu hr
  rw [norm_prod]
  have hterm : ∀ i ∈ Finset.range (n+1), ‖u * ((r:ℂ)^((2:ℤ)*i - n))‖ = (r:ℝ) ^ ((2:ℤ)*i - n) := by
    intro i _
    rw [norm_mul, hu, one_mul, norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  rw [Finset.prod_congr rfl hterm]
  have hkey : ∀ (s : Finset ℕ) (f : ℕ → ℤ), (∏ i ∈ s, (r:ℝ) ^ f i) = (r:ℝ) ^ (∑ i ∈ s, f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (ne_of_gt hr)]
  rw [hkey]
  have hsum : (∑ i ∈ Finset.range (n+1), ((2:ℤ)*i - n)) = 0 := by
    have hrefl := Finset.sum_range_reflect (fun i : ℕ => ((2:ℤ)*i - n)) (n+1)
    have h1 : (∑ i ∈ Finset.range (n+1), ((2:ℤ)*(↑(n - i)) - n)) = ∑ i ∈ Finset.range (n+1), (-(((2:ℤ)*i - n))) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcast : ((n - i : ℕ) : ℤ) = (n:ℤ) - i := Nat.cast_sub hle
      rw [hcast]
      ring
    have heq : (∑ i ∈ Finset.range (n+1), ((2:ℤ)*i - n)) = -(∑ i ∈ Finset.range (n+1), ((2:ℤ)*i - n)) := by
      calc (∑ i ∈ Finset.range (n+1), ((2:ℤ)*i - n))
          = ∑ i ∈ Finset.range (n+1), ((2:ℤ)*(↑(n - i)) - n) := hrefl.symm
        _ = ∑ i ∈ Finset.range (n+1), (-(((2:ℤ)*i - n))) := h1
        _ = -(∑ i ∈ Finset.range (n+1), ((2:ℤ)*i - n)) := Finset.sum_neg_distrib (f := fun i : ℕ => ((2:ℤ)*i - n))
    omega
  rw [hsum, zpow_zero]
