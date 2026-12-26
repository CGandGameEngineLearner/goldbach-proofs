import Mathlib
import Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.OrderCore

theorem Conjectures.Goldbach.SurplusAffineEndpoint : (by
  classical
  exact
    ∀ (f : ℕ → ℝ) (r : ℕ → ℝ → ℝ → ℝ),
    (∀ η : ℝ, 0 < η → ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ δ : ℝ, 0 < δ → δ < 1/20 → δ < d₀ →
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1/1000 → ε < e₀ →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    1 - Real.log 2 + r N δ ε - η ≤ f N / M) →
    (∀ η : ℝ, 0 < η → ∀ d₀ : ℝ, 0 < d₀ → ∃ δ : ℝ, 0 < δ ∧ δ < 1/20 ∧ δ < d₀ ∧
    ∀ e₀ : ℝ, 0 < e₀ → ∃ ε : ℝ, 0 < ε ∧ ε < 1/1000 ∧ ε < e₀ ∧
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    -2311067/10000000 - η ≤ r N δ ε) →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    (N:ℝ) ≤ 10 * (Real.log N)^2 * f N) := by
  classical
  intro f r hf hr
  let η : ℝ := 5/1000000000
  have hη : 0 < η := by norm_num [η]
  obtain ⟨d₀, hd₀, hδ⟩ := hf η hη
  obtain ⟨δ, hd, hd', hd'', he⟩ := hr η hη d₀ hd₀
  obtain ⟨e₀, he₀, hε⟩ := hδ δ hd hd' hd''
  obtain ⟨ε, he1, he2, he3, Nr, hNr⟩ := he e₀ he₀
  obtain ⟨Nf, hNf⟩ := hε ε he1 he2 he3
  refine ⟨max 2 (max Nf Nr), ?_⟩
  intro N hN hEven
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hp : (0 : ℝ) < N := lt_trans zero_lt_one hN1
  have hl : 0 < Real.log N := Real.log_pos hN1
  have ht : (6601/10000:ℝ) <
      (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) :=
    Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.K3OS.Goldbach.Linnik.twin_bounds.2.1
  let S := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) *
    ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
  have hS : (6601/5000:ℝ) ≤ S := by
    have hprod : (1:ℝ) ≤ ∏ p ∈ N.primeFactors.filter (2 < ·),
        ((p : ℝ)-1)/((p : ℝ)-2) := by
      apply Finset.one_le_prod₀
      intro p h
      have hp' : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp h).2
      exact (one_le_div (sub_pos.mpr hp')).mpr (by linarith)
    dsimp [S]
    exact le_trans (by norm_num : (6601/5000:ℝ) ≤ 2*(6601/10000)*1)
      (mul_le_mul (mul_le_mul_of_nonneg_left ht.le (by norm_num)) hprod zero_le_one
        (by positivity))
  have hs : 0 < S := by linarith only [hS]
  have hmain : 1 - Real.log 2 + r N δ ε - η ≤ f N / (S * (N:ℝ) / Real.log N ^ 2) :=
    hNf N (by omega) hEven
  have hbound : (757461/10000000:ℝ) ≤ f N / (S * (N:ℝ) / Real.log N ^ 2) := by
    apply le_trans _ hmain
    have haux := hNr N (by omega) hEven
    unfold η at haux ⊢
    linarith only [Real.log_two_lt_d9, haux]
  have hm := (le_div_iff₀ (by positivity : 0 < S * (N:ℝ) / Real.log N ^ 2)).mp hbound
  rw [← mul_div_assoc] at hm
  have hf' := (div_le_iff₀ (by positivity : 0 < Real.log N ^ 2)).mp hm
  linarith only [hf', mul_le_mul_of_nonneg_right hS hp.le, hp]


