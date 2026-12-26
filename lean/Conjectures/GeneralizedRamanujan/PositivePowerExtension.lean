import Mathlib

theorem Conjectures.GeneralizedRamanujan.PositivePowerExtension : (by
  classical
  exact ∀ (n : ℕ) (b c : Fin n → ℝ), (∀ i, 0 < b i) → (∀ m : ℕ, (∑ i, c i*(b i)^m)=0) → ∀ t : ℝ, (∑ i, c i*Real.rpow (b i) t)=0) := by
  intro n b c _ hm t
  classical
  let S : Finset ℝ := Finset.univ.image b
  let C (r : ℝ) : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin n => b i = r), c i
  have hgroup : ∀ f : ℝ → ℝ, ∑ i : Fin n, c i * f (b i) = ∑ r ∈ S, C r * f r := by
    intro f
    have hbi : (Finset.univ : Finset (Fin n)) =
        S.biUnion fun r => Finset.univ.filter (fun i : Fin n => b i = r) := by
      ext i; simp [S]
    conv_lhs => rw [hbi]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [C]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    · intro r1 _ r2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hCm : ∀ m : ℕ, ∑ r ∈ S, C r * r ^ m = 0 := fun m => by
    rw [← hgroup (fun r => r ^ m)]; exact hm m
  have hC0 : ∀ r0 ∈ S, C r0 = 0 := by
    intro r0 hr0
    let P : Polynomial ℝ := ∏ r ∈ S.erase r0, (Polynomial.C (r0 - r)⁻¹ * (Polynomial.X - Polynomial.C r))
    have hPeval : ∀ r ∈ S, P.eval r = if r = r0 then 1 else 0 := by
      intro r hr
      dsimp only [P]
      rw [Polynomial.eval_prod]
      split_ifs with h
      · subst h
        refine Finset.prod_eq_one fun r' hr' => ?_
        have hne : r - r' ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hr').symm
        simp [Polynomial.eval_mul, Polynomial.eval_sub, inv_mul_cancel₀ hne]
      · have hmem : r ∈ S.erase r0 := Finset.mem_erase.mpr ⟨h, hr⟩
        exact Finset.prod_eq_zero hmem (by simp)
    have hsum0 : ∑ r ∈ S, C r * P.eval r = 0 := by
      have hexp : ∀ r : ℝ, P.eval r = ∑ m ∈ P.support, P.coeff m * r ^ m := fun r =>
        Polynomial.eval_eq_sum (p := P) (x := r)
      calc ∑ r ∈ S, C r * P.eval r
          = ∑ r ∈ S, ∑ m ∈ P.support, P.coeff m * (C r * r ^ m) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [hexp r, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
        _ = ∑ m ∈ P.support, P.coeff m * ∑ r ∈ S, C r * r ^ m := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum ..).symm
        _ = 0 := by simp [hCm]
    have hsum1 : ∑ r ∈ S, C r * P.eval r = C r0 := by
      calc ∑ r ∈ S, C r * P.eval r
          = ∑ r ∈ S, if r = r0 then C r else 0 := by
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [hPeval r hr]; split_ifs <;> simp
        _ = C r0 := by simp [hr0]
    exact hsum1.symm.trans hsum0
  rw [hgroup (fun r => Real.rpow r t)]
  exact Finset.sum_eq_zero fun r hr => by rw [hC0 r hr, zero_mul]
