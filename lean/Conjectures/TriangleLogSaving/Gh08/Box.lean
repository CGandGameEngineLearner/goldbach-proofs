import Conjectures.TriangleLogSaving.Gh08.Triangle

open Finset Filter Real
open scoped Classical
noncomputable section
namespace AreaH

private theorem boxCount (x H : ℕ) (hx : 0 < x) (hH : 0 < H) :
    (box x H).card = ∑ v ∈ axis x H, (row x (H*v)).card := by
  rw [← card_sigma]
  apply card_bij (fun t _ => ⟨t.1,t.2⟩)
  · rintro ⟨v,w⟩ ht
    simp only [box, mem_filter, mem_product] at ht
    obtain ⟨⟨hv,hw⟩,h₁,h₂,h₃,h₄⟩ := ht
    have hk : x < 4*(H*v) := by
      by_contra! hn
      have he : w = 3*(H*v) := by omega
      have hp := (mem_filter.mp hw).2
      have h3 : 3 ∣ w := ⟨_,he⟩
      have hv2 := (mem_filter.mp hv).2.two_le
      have hk2 : v ≤ H*v := Nat.le_mul_of_pos_left _ hH
      rcases (Nat.dvd_prime hp).mp h3 with h | h <;> omega
    have hk' : H*v ≤ x := by omega
    have hp : 0 < (x:ℝ) := by exact_mod_cast hx
    simp only [mem_sigma, axis, row, mem_filter, axis_eq hx hH]
    refine ⟨⟨hv, (lt_div_iff₀ hp).mpr ?_, (div_le_one hp).mpr (by exact_mod_cast hk')⟩,
      hw,h₁,h₂,h₃,h₄⟩
    linarith [show (x:ℝ) < 4*(↑(H*v):ℝ) by exact_mod_cast hk]
  · rintro ⟨v,w⟩ _ ⟨v',w'⟩ _ h
    simpa using h
  · rintro ⟨v,w⟩ ht
    simp only [mem_sigma, axis, row, mem_filter] at ht
    exact ⟨(v,w), mem_filter.mpr ⟨mem_product.mpr ⟨ht.1.1,ht.2.1⟩,ht.2.2⟩,rfl⟩

theorem weighted (ε : ℝ) (he : 0 < ε) : ∃ Y₀ : ℝ, ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ H : ℕ, 0 < H →
    let Y := (x:ℝ)/H
    Y₀ ≤ Y → |(box x H).card * (Real.log x / (x:ℝ)) * (Real.log Y / Y) - 3/8| ≤ ε := by
  have hd : 0 < ε/4 := by positivity
  obtain ⟨Y₀,hY⟩ := eventually_atTop.mp ((strip _ hd).and (pnt 1 one_pos))
  obtain ⟨x₀,hx⟩ := eventually_atTop.mp (triangle _ hd)
  refine ⟨max Y₀ 1, max x₀ 1, ?_⟩
  intro x h H hH Y hy
  obtain ⟨hx₀,hx1⟩ := max_le_iff.mp h
  obtain ⟨hy₀,hy1⟩ := max_le_iff.mp hy
  have hyx : Y ≤ x := div_le_self (by positivity) (by exact_mod_cast hH)
  have hw : 0 ≤ Real.log Y / Y := div_nonneg (Real.log_nonneg hy1) (by linarith)
  have hs := (hY Y hy₀).1 x hyx
  have hp := (hY Y hy₀).2 x hyx (1/4) 1 le_rfl (by norm_num) (by norm_num)
  have hmass : (∑ _v ∈ axis x H, Real.log Y / Y) ≤ 2 := by
    exact le_trans (sub_le_iff_le_add.mp (abs_le.mp hp).2) (by norm_num)
  rw [boxCount x H hx1 hH, Nat.cast_sum, sum_mul, sum_mul]
  refine (abs_sub_le _ (∑ v ∈ axis x H, Real.log Y / Y * tent ((v:ℝ)/Y)) _).trans ?_
  rw [← sum_sub_distrib]
  refine (add_le_add ((abs_sum_le_sum_abs _ _).trans ?_) hs).trans
    (show 2 * (ε/4) + ε/4 ≤ ε by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hmass hd.le)
  rw [sum_mul]
  apply sum_le_sum
  intro v hv
  obtain ⟨hl,hu⟩ := bounds hx1 hH hv
  have ha : (v:ℝ)/Y = ((H*v:ℕ):ℝ)/x := axis_eq hx1 hH v
  rw [ha, mul_comm _ (Real.log Y / Y), ← mul_sub, abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (hx x hx₀ (H*v) hl hu) hw

end AreaH
