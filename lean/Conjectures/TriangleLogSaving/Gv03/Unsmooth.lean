import Mathlib

open Finset Filter
namespace CellP

private theorem sandwich (S : Finset ℕ) (w : ℕ → ℝ) (L : ℝ)
    (hw : ∀ x ∈ S, L - 2 ≤ w x ∧ w x ≤ L) :
    (S.card : ℝ) * (L - 2) ≤ ∑ x ∈ S, w x ∧ (∑ x ∈ S, w x) ≤ S.card * L := by
  constructor
  · simpa only [sum_const, nsmul_eq_mul] using (sum_le_sum (s := S) (f := fun _ => L - 2) (g := w)
      fun x hx => (hw x hx).1)
  · simpa only [sum_const, nsmul_eq_mul] using (sum_le_sum (s := S) (f := w) (g := fun _ => L)
      fun x hx => (hw x hx).2)

theorem unsmooth (B H : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (m L p : ℕ → ℝ)
    (ht : Tendsto L atTop atTop)
    (hp : ∀ᶠ n in atTop, 0 < m n ∧ 0 ≤ p n ∧ H n ⊆ B n ∧
      ∀ x ∈ B n, L n - 2 ≤ w n x ∧ w n x ≤ L n)
    (hb : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      |(∑ x ∈ B n, w n x) - m n| ≤ δ * m n)
    (hh : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      |(∑ x ∈ H n, w n x) - m n * p n| ≤ δ * m n)
    (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, |((H n).card:ℝ) - (B n).card * p n| ≤ ε * (B n).card := by
  filter_upwards [hp, ht.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop (16 / ε)), hb (1/2) (by norm_num),
    hh (1/2) (by norm_num), hb (ε/16) (by positivity), hh (ε/16) (by positivity)]
    with n hn hl hε b₀ h₀ b h
  obtain ⟨hm, hpn, hs, hw⟩ := hn
  have hsub : (∑ x ∈ H n, w n x) ≤ ∑ x ∈ B n, w n x :=
    sum_le_sum_of_subset_of_nonneg hs fun x hx _ => by linarith [(hw x hx).1]
  rw [abs_le] at b₀ h₀ b h ⊢
  have hpt : p n ≤ 3 := by
    apply le_of_mul_le_mul_left _ hm
    linarith
  obtain ⟨bl, bu⟩ := sandwich _ _ _ hw
  obtain ⟨hlow, hu⟩ := sandwich (H n) (w n) (L n) fun x hx => hw x (hs hx)
  have hc : ((H n).card : ℝ) ≤ (B n).card := by exact_mod_cast card_le_card hs
  have hm' : m n ≤ 2 * (B n).card * L n := by linarith
  have herr := mul_le_mul_of_nonneg_left hm' he.le
  have hscale := mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp hε)
    (Nat.cast_nonneg (α := ℝ) (B n).card)
  have hcost := mul_le_mul_of_nonneg_left hpt (Nat.cast_nonneg (α := ℝ) (B n).card)
  have hδ := mul_le_mul_of_nonneg_left hpt (show 0 ≤ ε * m n by positivity)
  have hL : 0 < L n := by linarith
  constructor
  · apply le_of_mul_le_mul_right _ hL
    linarith only [mul_le_mul_of_nonneg_right bl hpn, mul_le_mul_of_nonneg_right b.2 hpn,
      h.1, hu, hcost, hδ, herr, hscale]
  · apply le_of_mul_le_mul_right _ hL
    linarith only [mul_le_mul_of_nonneg_right bu hpn, mul_le_mul_of_nonneg_right b.1 hpn,
      h.2, hlow, hc, hδ, herr, hscale, Nat.cast_nonneg (α := ℝ) (B n).card]

end CellP
