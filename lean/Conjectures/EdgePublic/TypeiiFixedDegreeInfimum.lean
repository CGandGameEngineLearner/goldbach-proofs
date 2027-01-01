import Mathlib

theorem Conjectures.EdgePublic.TypeiiFixedDegreeInfimum : (by
  classical
  exact (∀ (X : Type) (deg : X → ℤ) (E : X → ℝ) (good : X → Prop)
    (conj : X → X) (γ : ℝ), 0 < γ → (∀ x, 0 ≤ E x) →
  (∀ x, deg (conj x) = -deg x ∧ E (conj x) = E x) →
  (∀ x, 0 < deg x → ∀ ε : ℝ, 0 < ε →
    ∃ y, good y ∧ deg y = deg x ∧ E y ≤ E x + ε) →
  (∀ y, good y → 0 < deg y → ∃ δ : ℝ, 0 < δ ∧
    (deg y : ℝ)*γ + ((deg y : ℝ)-1)*δ ≤ E y) →
  (∀ x, 0 < deg x → (∀ y, deg y = deg x → E x ≤ E y) → good x) →
  (∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ y, deg y = (k : ℤ) ∧ E y ≤ (k : ℝ)*γ + ε) →
  ∀ n : ℤ, IsGLB {a : ℝ | ∃ x, deg x = n ∧ E x = a} (|(n : ℝ)| * γ) ∧
    (2 ≤ |n| → ∀ x, deg x = n → |(n : ℝ)| * γ < E x))) := by
  classical
  intro X deg E good conj γ hg hE hc ha hl hmin hu n
  let d := |n|
  have d0 : 0 ≤ d := abs_nonneg n
  have dc : |(n:ℝ)| = (d:ℝ) := by simp [d]
  have pos (x : X) (hx : deg x = d) : (d:ℝ) * γ ≤ E x := by
    by_cases hh : d = 0
    · simpa [hh] using hE x
    have dp : 0 < deg x := by omega
    by_contra! hv
    obtain ⟨y,hy,he,hy'⟩ := ha x dp (((d:ℝ)*γ - E x)/2) (by linarith)
    obtain ⟨δ,hδ,hb⟩ := hl y hy (by omega)
    rw [he,hx] at hb
    have ho : (1:ℝ) ≤ d := by exact_mod_cast (show (1:ℤ) ≤ d by omega)
    linarith [mul_nonneg (sub_nonneg.mpr ho) hδ.le]
  have flip (x : X) (hx : deg x = n) : ∃ y, deg y = d ∧ E y = E x := by
    rcases le_total 0 n with h|h
    · exact ⟨x, hx.trans (abs_of_nonneg h).symm, rfl⟩
    · exact ⟨conj x, by rw [(hc x).1,hx]; exact (abs_of_nonpos h).symm, (hc x).2⟩
  rw [dc]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := flip x hx
    rw [← he]
    exact pos y hy
  · intro b hb
    by_contra! hv
    obtain ⟨y,hy,he⟩ := hu d.toNat ((b-(d:ℝ)*γ)/2) (by linarith)
    have ho : ((d.toNat:ℕ):ℝ) = d := by exact_mod_cast Int.toNat_of_nonneg d0
    rw [ho] at he
    rw [Int.toNat_of_nonneg d0] at hy
    have hbe : b ≤ E y := by
      apply hb
      rcases le_total 0 n with h|h
      · exact ⟨y,hy.trans (abs_of_nonneg h),rfl⟩
      · exact ⟨conj y, by rw [(hc y).1,hy,show d = -n from abs_of_nonpos h, neg_neg],(hc y).2⟩
    linarith
  · intro h2 x hx
    change 2 ≤ d at h2
    obtain ⟨y,hy,he⟩ := flip x hx
    rw [← he]
    by_contra! hw
    have hy' : good y := hmin y (by omega) fun z hz => hw.trans (pos z (hz.trans hy))
    obtain ⟨δ,hδ,hb⟩ := hl y hy' (by omega)
    rw [hy] at hb
    have ho : (1:ℝ) < d := by exact_mod_cast (show (1:ℤ) < d by omega)
    linarith [mul_pos (sub_pos.mpr ho) hδ]