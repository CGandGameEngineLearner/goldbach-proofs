import Mathlib

/-- Restores the registered lemma `L-log-rank-adjacent-variance`. -/


private lemma popoviciu {α : Type*} (Y : Finset α) (f : α → ℝ) (m M : ℝ) (hY : Y.Nonempty)
    (hlo : ∀ B ∈ Y, m ≤ f B) (hhi : ∀ B ∈ Y, f B ≤ M) :
    (Finset.sum Y (fun B => (f B - Finset.sum Y f / (Y.card:ℝ))^2)) / (Y.card:ℝ) ≤ (M - m)^2 / 4 := by
  set μ : ℝ := Finset.sum Y f / (Y.card:ℝ) with hμdef
  have hyc : (0:ℝ) < (Y.card:ℝ) := by
    have : 0 < Y.card := Finset.card_pos.mpr hY
    exact_mod_cast this
  have hsumf : Finset.sum Y f = μ * (Y.card:ℝ) := by
    rw [hμdef]
    field_simp
  have hsqpt : ∀ B ∈ Y, f B ^ 2 ≤ (m + M) * f B - m * M := by
    intro B hB
    have h1 : m ≤ f B := hlo B hB
    have h2 : f B ≤ M := hhi B hB
    nlinarith
  have hsqle : Finset.sum Y (fun B => f B ^ 2) ≤ (m + M) * Finset.sum Y f - (Y.card:ℝ) * (m * M) := by
    have hs := Finset.sum_le_sum hsqpt
    have he : Finset.sum Y (fun B => (m + M) * f B - m * M)
        = (m + M) * Finset.sum Y f - (Y.card:ℝ) * (m * M) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [he] at hs
    exact hs
  have hvar : Finset.sum Y (fun B => (f B - μ)^2)
      = Finset.sum Y (fun B => f B^2) - 2*μ*Finset.sum Y f + (Y.card:ℝ)*μ^2 := by
    have hpt : ∀ B, (f B - μ)^2 = f B^2 - 2*μ*f B + μ^2 := by intro B; ring
    rw [Finset.sum_congr rfl (fun B hB => hpt B)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
  have hrhs : (Y.card:ℝ) * ((M - μ) * (μ - m))
      = (Y.card:ℝ) * ((m + M) * μ - m * M - μ * μ) := by ring
  have hkey : Finset.sum Y (fun B => f B^2) - 2*μ*Finset.sum Y f + (Y.card:ℝ)*μ^2
      ≤ (Y.card:ℝ) * ((M - μ) * (μ - m)) := by
    rw [hrhs]
    have h1 : (m + M) * Finset.sum Y f - (Y.card:ℝ) * (m * M) - 2*μ*Finset.sum Y f
        + (Y.card:ℝ)*μ^2 = (Y.card:ℝ) * ((m + M) * μ - m * M - μ * μ) := by
      rw [hsumf]; ring
    linarith [hsqle, h1]
  have hbound : (M - μ) * (μ - m) ≤ (M - m)^2 / 4 := by
    nlinarith [sq_nonneg ((M - μ) - (μ - m))]
  rw [hvar, div_le_iff₀ hyc]
  nlinarith [hkey, hbound, hyc]

theorem Conjectures.LogRank.AdjacentVariance :
    ∀ (n : ℕ) (A : Finset (Fin n)) (Y : Finset (Finset (Fin n))) (a : ℤ), let adj := fun (A B : Finset (Fin n)) (a : ℤ) => ((A ∩ B).card : ℤ) = a ∨ ((A ∩ B).card : ℤ) = a+1; let varY := fun (A : Finset (Fin n)) => let f := fun B : Finset (Fin n) => ((A ∩ B).card : ℝ); let avg := Finset.sum Y f / (Y.card : ℝ); Finset.sum Y (fun B => (f B - avg)^2) / (Y.card : ℝ); Y.Nonempty → (∀ B ∈ Y, adj A B a) → varY A ≤ 1/4 := by
  intro n A Y a
  dsimp only
  intro hY hadj
  have hlo : ∀ B ∈ Y, (a:ℝ) ≤ ((A ∩ B).card : ℝ) := by
    intro B hB
    have h : (a:ℤ) ≤ ((A ∩ B).card : ℤ) := by
      rcases hadj B hB with h | h <;> omega
    exact_mod_cast h
  have hhi : ∀ B ∈ Y, ((A ∩ B).card : ℝ) ≤ ((a:ℝ)+1) := by
    intro B hB
    have h : ((A ∩ B).card : ℤ) ≤ a + 1 := by
      rcases hadj B hB with h | h <;> omega
    have h' : ((A ∩ B).card : ℝ) ≤ (a:ℝ) + 1 := by exact_mod_cast h
    linarith
  have hmain := popoviciu Y (fun B : Finset (Fin n) => ((A ∩ B).card : ℝ)) (a:ℝ) ((a:ℝ)+1) hY hlo hhi
  have h1 : ((a:ℝ)+1 - (a:ℝ))^2 / 4 = 1/4 := by ring
  rw [h1] at hmain
  exact hmain
