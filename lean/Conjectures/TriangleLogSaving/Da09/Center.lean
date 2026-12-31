import Conjectures.TriangleLogSaving.Da09.Prime

open Finset Filter Real

namespace Lad

theorem center : ∀ᶠ Y : ℕ in atTop, ∀ B : Finset ℕ, (B.card:ℝ) ≤ Y/(log Y)^12 →
    ∃ N : ℕ, N ∉ B ∧ Even N ∧ 21*Y ≤ 20*N ∧ 4*N ≤ 5*Y ∧ 1 ≤ (gold N).card := by
  filter_upwards [prime, tendsto_natCast_atTop_atTop.eventually
    (tendsto_log_atTop.eventually (eventually_ge_atTop 2)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1000:ℝ))]
    with Y hP hl hy B hb
  change 2 ≤ log Y at hl
  have many (a b : ℝ) (ha : (Y:ℝ) ≤ 3*a) (hab : a + Y/100 ≤ b)
      (hu : b ≤ 2*a) (hz : b ≤ Y) : B.card < (box Y a b).card := by
    have h : 100 ≤ a := by linarith
    have h4 : (Y:ℝ) ≤ a^4 := by
      nlinarith [show a^2 ≤ a^4 from pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 4)]
    have he := (abs_le.mp (hP a b h h4 (by linarith) hu hz)).1
    by_contra! hle
    have hl' : 0 < log Y := by linarith
    have hsum : (∑ p ∈ box Y a b, log p) ≤ Y/(log Y)^12 * log Y := by
      calc
        _ ≤ ∑ _p ∈ box Y a b, log Y := by
          apply sum_le_sum
          intro p hp
          obtain ⟨hp',_,_⟩ := (mem_filter.mp hp).2
          exact log_le_log (by exact_mod_cast hp'.pos)
            (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).2)
        _ = ((box Y a b).card:ℝ) * log Y := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hle).trans hb) hl'.le
    have hh : (Y:ℝ)/100 ≤ (Y*log Y+a)/(log Y)^12 := by
      rw [add_div, mul_div_right_comm]
      linarith
    have hm : 100 * (log Y + 1) < (log Y)^12 := by
      have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hl 11
      nlinarith [mul_le_mul_of_nonneg_right h1 hl'.le]
    linarith [(le_div_iff₀ (by positivity : 0 < (log Y)^12)).mp hh,
      mul_lt_mul_of_pos_left hm (show 0 < (Y:ℝ) by linarith)]
  obtain ⟨q,hq⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le B.card)
    (many (68*Y/100) (70*Y/100) (by linarith) (by linarith) (by linarith) (by linarith)))
  have hp := many (40*Y/100) (41*Y/100) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨p,hp',hB⟩ : ∃ p ∈ box Y (40*Y/100) (41*Y/100), p+q ∉ B := by
    by_contra! hc
    exact hp.not_ge (card_le_card_of_injOn (fun p => p+q) hc
      (fun _ _ _ _ he => Nat.add_right_cancel he))
  obtain ⟨pq,ql,qu⟩ := (mem_filter.mp hq).2
  obtain ⟨pp,pl,pu⟩ := (mem_filter.mp hp').2
  have p2 : 2 < p := by exact_mod_cast (show (2:ℝ) < p by linarith)
  have q2 : 2 < q := by exact_mod_cast (show (2:ℝ) < q by linarith)
  have ltq : p < q := by exact_mod_cast (show (p:ℝ) < q by linarith)
  have ltp : q < 2*p := by exact_mod_cast (show (q:ℝ) < 2*p by linarith)
  refine ⟨p+q,hB,(pp.odd_of_ne_two p2.ne').add_odd (pq.odd_of_ne_two q2.ne'),?_,?_,?_⟩
  · exact_mod_cast (show 21*(Y:ℝ) ≤ 20*(p+(q:ℝ)) by linarith)
  · exact_mod_cast (show 4*(p+(q:ℝ)) ≤ 5*Y by linarith)
  · apply card_pos.mpr
    refine ⟨p, ?_⟩
    simp only [gold, fine, mem_filter, mem_Icc, Nat.add_sub_cancel_left, pp.minFac_eq]
    refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩,pq,?_⟩,?_⟩,pp⟩
    · nlinarith [show p^2 ≤ p^3 from pow_le_pow_right₀ (by omega) (by decide : 2 ≤ 3)]
    · rintro ⟨r,hr⟩
      exact (Nat.prime_iff.mp pp).not_isSquare ⟨r, by rw [← sq, hr]⟩

end Lad
