import Mathlib

theorem Conjectures.Goldbach.RoughS0FourTupleEulerCancelAndWall23Core : (by
  classical
  exact
    ((2 : ℝ) * 2 * (1 - (1 : ℝ) / 2) ^ 2 = 1 ∧
      (∀ p : ℕ, p.Prime → 2 < p →
        (((p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2) *
          ((p : ℝ) / ((p : ℝ) - 2)) * (1 - 1 / (p : ℝ)) ^ 2 = 1) ∧
        (((p : ℝ) / ((p : ℝ) - 1)) * ((p : ℝ) / ((p : ℝ) - 1)) *
          (1 - 1 / (p : ℝ)) ^ 2 = 1))) ∧
    (∀ (p : ℕ) [Fact p.Prime] (m : ZMod p),
      2 < p → m ≠ 0 →
      let ap : ZMod p → ℝ := fun h =>
        if h = 0 then (p : ℝ) / ((p : ℝ) - 2)
        else if h = m ∨ h = -m then (p : ℝ) * ((p : ℝ) - 3) / ((p : ℝ) - 2) ^ 2
        else (p : ℝ) * ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2
      (1 / (p : ℝ)) * (∑ h : ZMod p, ap h) = 1) ∧
    (∀ (M k : ℕ) (E : Fin M → ℝ),
      1 ≤ M → 1 ≤ k → (∀ i, 0 ≤ E i) →
      (((1 / (M : ℝ)) * ∑ i : Fin M, (E i) ^ 2) ^ (2 * k) ≤
        ((1 / (M : ℝ)) * ∑ i : Fin M,
          ((E i) ^ 2) ^ ((2 * (k : ℝ)) / (2 * (k : ℝ) - 1))) ^ (2 * k - 1))) ∧
    (∀ (S : Finset ℕ) (N k : ℕ) (R2 SS : ℕ → ℝ) (c0 : ℝ),
      1 ≤ k → 2 * N ∈ S → 0 ≤ c0 → c0 ≤ SS (2 * N) →
      R2 (2 * N) ≤ (1 / 2 : ℝ) * SS (2 * N) * (2 * (N : ℝ)) →
      (c0 * (N : ℝ)) ^ (2 * k) ≤
        ∑ m ∈ S, |R2 m - SS m * (m : ℝ)| ^ (2 * k))) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, fun p _ hp2 => ?_⟩
    have hp : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp2' : (p : ℝ) - 2 ≠ 0 := by linarith
    constructor <;> field_simp [hp0, hp1, hp2']
  · intro p _ m hp2 hm
    dsimp only
    have hp : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp2' : (p : ℝ) - 2 ≠ 0 := by linarith
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h2
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    have hm_neg : m ≠ -m := by
      intro h
      have h2m : (2 : ZMod p) * m = 0 := by
        calc (2 : ZMod p) * m = m + m := by ring
          _ = m + (-m) := by rw [← h]
          _ = 0 := add_neg_cancel m
      exact (mul_eq_zero.mp h2m).elim h2ne hm
    have hnegm0 : -m ≠ 0 := neg_ne_zero.mpr hm
    set c0 : ℝ := (p : ℝ) / ((p : ℝ) - 2)
    set c1 : ℝ := (p : ℝ) * ((p : ℝ) - 3) / ((p : ℝ) - 2) ^ 2
    set c2 : ℝ := (p : ℝ) * ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2
    have hrew : ∀ h : ZMod p,
        (if h = 0 then c0 else if h = m ∨ h = -m then c1 else c2) =
          c2 + (if h = 0 then c0 - c2 else 0) +
            (if h = m then c1 - c2 else 0) +
            (if h = -m then c1 - c2 else 0) := by
      intro h
      by_cases h0 : h = 0
      · subst h0; simp [hm.symm, hnegm0.symm]
      · by_cases h1 : h = m
        · subst h1; simp [h0, hm_neg]
        · by_cases h2 : h = -m
          · subst h2; simp [h0, h1]
          · simp [h0, h1, h2]
    simp_rw [hrew]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp [Finset.sum_const, ZMod.card p, nsmul_eq_mul, c0, c1, c2]
    field_simp [hp0, hp2']
    ring
  · intro M k E hM hk _
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hM0 : (M : ℝ) ≠ 0 := ne_of_gt hMpos
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hden : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
    set q : ℝ := (2 * (k : ℝ)) / (2 * (k : ℝ) - 1)
    have hq : 1 ≤ q := by
      rw [one_le_div hden]
      linarith
    have hconv := (convexOn_rpow hq).map_sum_le
      (t := (Finset.univ : Finset (Fin M)))
      (w := fun _ : Fin M => (1 / (M : ℝ)))
      (p := fun i : Fin M => (E i) ^ 2)
      (by intro _ _; positivity)
      (by simp [Finset.sum_const, nsmul_eq_mul, hM0])
      (by intro i _; exact sq_nonneg (E i))
    simp only [smul_eq_mul] at hconv
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hconv
    have hsum_nn : 0 ≤ (1 / (M : ℝ)) * ∑ i : Fin M, (E i) ^ 2 := by positivity
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hsum_nn q) hconv (2 * k - 1)
    have hexp : q * ((2 * k - 1 : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) := by
      have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        rfl
      rw [hcast]
      dsimp only [q]
      field_simp [ne_of_gt hden]
      push_cast
      rfl
    rwa [← Real.rpow_natCast _ (2 * k - 1), ← Real.rpow_mul hsum_nn, hexp,
      Real.rpow_natCast] at hpow
  · intro S N k R2 SS c0 _ hmem hc0 hSS hR2
    have hterm : (c0 * (N : ℝ)) ^ (2 * k) ≤
        |R2 (2 * N) - SS (2 * N) * ((2 * N : ℕ) : ℝ)| ^ (2 * k) := by
      apply pow_le_pow_left₀ (by positivity)
      have hcast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
      rw [hcast]
      have hle : c0 * (N : ℝ) ≤ SS (2 * N) * (2 * (N : ℝ)) - R2 (2 * N) := by
        nlinarith
      calc c0 * (N : ℝ) ≤ SS (2 * N) * (2 * (N : ℝ)) - R2 (2 * N) := hle
        _ = -(R2 (2 * N) - SS (2 * N) * (2 * (N : ℝ))) := by ring
        _ ≤ |R2 (2 * N) - SS (2 * N) * (2 * (N : ℝ))| := neg_le_abs _
    exact hterm.trans (Finset.single_le_sum (f := fun m => |R2 m - SS m * (m : ℝ)| ^ (2 * k))
      (fun m _ => by positivity) hmem)
