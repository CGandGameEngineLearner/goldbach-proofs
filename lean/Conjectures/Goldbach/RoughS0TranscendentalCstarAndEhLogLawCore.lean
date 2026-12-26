import Mathlib

theorem partStar1 : (∀ (F : ℝ → ℝ) (eg θ c : ℝ),
      0 < eg → 1 / 2 < θ → θ < 1 → 1 < c → c < 2 →
      ContinuousOn F (Set.Ioi (0 : ℝ)) →
      (∀ u ∈ Set.Ioc (0 : ℝ) 3, F u = 2 * eg / u) →
      let β : ℝ := c * (1 - θ)
      let v : ℝ := 2 / β
      let sLo : ℝ := v * (θ - 1 + β)
      sLo = 2 * (c - 1) / c ∧ 0 < sLo ∧ sLo < 1 ∧
      (∫ u in sLo..(1 : ℝ), F u / eg) = 2 * Real.log (c / (2 * (c - 1))) ∧
      v / eg - (v * θ / eg + 2 * Real.log (c / (2 * (c - 1)))) =
        2 / (c * eg) - 2 * Real.log (c / (2 * (c - 1)))) := by
  intro F e t c he ht ht' hc hc' _ heq b v s
  have cp : 0 < c := by linarith
  have tp : 0 < 1-t := by linarith
  have es : s = 2 * (c-1) / c := by
    dsimp [s,v,b]
    field_simp
    ring
  have sp : 0 < s := by rw [es]; exact div_pos (by linarith) cp
  have sl : s < 1 := by rw [es,div_lt_iff₀ cp]; linarith
  refine ⟨es, sp, sl, ?_, ?_⟩
  · have h := integral_one_div_of_pos sp (by norm_num : (0:ℝ)<1)
    have hec : 1/s = c/(2*(c-1)) := by rw [es, one_div, inv_div]
    rw [← hec, ← h, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le sl.le]
    intro u hu
    dsimp only
    have up : 0 < u := sp.trans_le hu.1
    rw [heq u ⟨up, by linarith [hu.2]⟩]
    field_simp
  · have h : v/e - v*t/e = 2/(c*e) := by
      dsimp [v,b]
      field_simp
    linarith only [h]

theorem partStar2 : (∀ (eg : ℝ), 178107 / 100000 < eg → eg < 178108 / 100000 →
      let g : ℝ → ℝ := fun c => 1 / (c * eg) - Real.log (c / (2 * (c - 1)))
      StrictMonoOn g (Set.Ioi (1 : ℝ)) ∧
      g (1529 / 1000) < 0 ∧ 0 < g (1531 / 1000) ∧
      ∃! cStar : ℝ, 1 < cStar ∧ g cStar = 0 ∧
        1529 / 1000 < cStar ∧ cStar < 1531 / 1000 ∧
        (∀ c : ℝ, cStar < c → 0 < g c)) := by
  intro eg he hu g
  have heg : 1 < eg := by linarith
  have he0 : 0 < eg := by linarith
  have hm : StrictMonoOn g (Set.Ioi (1 : ℝ)) := by
    intro a ha b hb hab
    change 1 < a at ha
    change 1 < b at hb
    have a0 : 0 < a := by linarith
    have b0 : 0 < b := by linarith
    have a1 : 0 < a-1 := by linarith
    have b1 : 0 < b-1 := by linarith
    have h := Real.log_le_sub_one_of_pos (show 0 < (b/(2*(b-1)))/(a/(2*(a-1))) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    have hr : (b/(2*(b-1)))/(a/(2*(a-1))) - 1 = -((b-a)/(a*(b-1))) := by
      field_simp
      ring
    rw [hr] at h
    have hc : (b-a)/(a*b*eg) < (b-a)/(a*(b-1)) := by
      apply div_lt_div_of_pos_left (by linarith) (by positivity)
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left (by nlinarith) a0
    rw [show (b-a)/(a*b*eg) = 1/(a*eg)-1/(b*eg) by field_simp] at hc
    dsimp [g]
    linarith
  have hlo : g (1529/1000) < 0 := by
    have h := (abs_le.mp (Real.abs_log_sub_add_sum_range_le
      (show |(471:ℝ)/1529| < 1 by norm_num) 6)).2
    rw [show (1:ℝ)-471/1529=((1529/1000)/(2*(1529/1000-1)))⁻¹ by norm_num, Real.log_inv] at h
    have h1 : 1 / ((1529/1000)*eg) < (3675/10000 : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    dsimp [g]
    norm_num [Finset.sum_range_succ] at h h1 ⊢
    linarith
  have hhi : 0 < g (1531/1000) := by
    have h := (abs_le.mp (Real.abs_log_sub_add_sum_range_le
      (show |(469:ℝ)/1531| < 1 by norm_num) 6)).1
    rw [show (1:ℝ)-469/1531=((1531/1000)/(2*(1531/1000-1)))⁻¹ by norm_num, Real.log_inv] at h
    have h1 : (3665/10000:ℝ) < 1 / ((1531/1000)*eg) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    dsimp [g]
    norm_num [Finset.sum_range_succ] at h h1 ⊢
    linarith
  have hcont : ContinuousOn g (Set.Icc (1529/1000) (1531/1000)) := by
    intro x hx
    have hx1 : 1 < x := by linarith [hx.1]
    have hx0 : 0 < x := by linarith
    have hx2 : 0 < x-1 := by linarith
    dsimp [g]
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  obtain ⟨x, hx, hxg⟩ := intermediate_value_Icc (by norm_num : (1529:ℝ)/1000 ≤ 1531/1000)
    hcont (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hlo.le,hhi.le⟩)
  have hx1 : 1 < x := by linarith [hx.1]
  refine ⟨hm,hlo,hhi,x,⟨hx1,hxg,lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_,?_⟩,?_⟩
  · intro h
    rw [← h] at hxg
    exact hlo.ne hxg
  · intro h
    rw [h] at hxg
    exact hhi.ne hxg.symm
  · intro c hc
    exact hxg ▸ hm hx1 (lt_trans hx1 hc) hc
  · intro y hy
    exact hm.injOn hy.1 hx1 (hy.2.1.trans hxg.symm)

theorem partStar3 : (∀ (z D1 D2 q1 q2 d1 d2 : ℕ),
      q1.Prime → q2.Prime → z ≤ q1 → z ≤ q2 →
      d1 ≠ 0 → d2 ≠ 0 →
      (∀ p ∈ d1.primeFactors, p < min z D1) →
      (∀ p ∈ d2.primeFactors, p < min z D2) →
      q1 * d1 = q2 * d2 →
      q1 = q2 ∧ d1 = d2 ∧ Nat.Coprime q1 d1) := by
  intro z D1 D2 q1 q2 d1 d2 h1 h2 hz1 _ hd1 hd2 hs₁ hs₂ he
  have hs1 := fun p hp => (lt_min_iff.mp (hs₁ p hp)).1
  have hs2 := fun p hp => (lt_min_iff.mp (hs₂ p hp)).1
  have hn (d : ℕ) (hd : d ≠ 0) (hs : ∀ p ∈ d.primeFactors, p < z) : ¬ q1 ∣ d :=
    fun h => (not_lt_of_ge hz1) (hs q1 (Nat.mem_primeFactors.mpr ⟨h1, h, hd⟩))
  have hdiv : q1 ∣ q2 * d2 := he ▸ dvd_mul_right q1 d1
  have heq := (Nat.prime_dvd_prime_iff_eq h1 h2).mp
    ((h1.dvd_mul.mp hdiv).resolve_right (hn d2 hd2 hs2))
  subst q2
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left h1.pos he, h1.coprime_iff_not_dvd.mpr (hn d1 hd1 hs1)⟩

theorem partStar4 : (∀ (cStar θ : ℝ), cStar < 1531 / 1000 → 0 < θ → θ < 1 →
      cStar * (1 - θ) < (7655 / 10000 : ℝ) * (2 * (1 - θ))) := by
  intro c θ hc _ hθ
  nlinarith [mul_lt_mul_of_pos_right hc (sub_pos.mpr hθ)]

theorem Conjectures.Goldbach.RoughS0TranscendentalCstarAndEhLogLawCore : (by
  classical
  exact
    (∀ (F : ℝ → ℝ) (eg θ c : ℝ),
      0 < eg → 1 / 2 < θ → θ < 1 → 1 < c → c < 2 →
      ContinuousOn F (Set.Ioi (0 : ℝ)) →
      (∀ u ∈ Set.Ioc (0 : ℝ) 3, F u = 2 * eg / u) →
      let β : ℝ := c * (1 - θ)
      let v : ℝ := 2 / β
      let sLo : ℝ := v * (θ - 1 + β)
      sLo = 2 * (c - 1) / c ∧ 0 < sLo ∧ sLo < 1 ∧
      (∫ u in sLo..(1 : ℝ), F u / eg) = 2 * Real.log (c / (2 * (c - 1))) ∧
      v / eg - (v * θ / eg + 2 * Real.log (c / (2 * (c - 1)))) =
        2 / (c * eg) - 2 * Real.log (c / (2 * (c - 1)))) ∧
    (∀ (eg : ℝ), 178107 / 100000 < eg → eg < 178108 / 100000 →
      let g : ℝ → ℝ := fun c => 1 / (c * eg) - Real.log (c / (2 * (c - 1)))
      StrictMonoOn g (Set.Ioi (1 : ℝ)) ∧
      g (1529 / 1000) < 0 ∧ 0 < g (1531 / 1000) ∧
      ∃! cStar : ℝ, 1 < cStar ∧ g cStar = 0 ∧
        1529 / 1000 < cStar ∧ cStar < 1531 / 1000 ∧
        (∀ c : ℝ, cStar < c → 0 < g c)) ∧
    (∀ (z D1 D2 q1 q2 d1 d2 : ℕ),
      q1.Prime → q2.Prime → z ≤ q1 → z ≤ q2 →
      d1 ≠ 0 → d2 ≠ 0 →
      (∀ p ∈ d1.primeFactors, p < min z D1) →
      (∀ p ∈ d2.primeFactors, p < min z D2) →
      q1 * d1 = q2 * d2 →
      q1 = q2 ∧ d1 = d2 ∧ Nat.Coprime q1 d1) ∧
    (∀ (cStar θ : ℝ), cStar < 1531 / 1000 → 0 < θ → θ < 1 →
      cStar * (1 - θ) < (7655 / 10000 : ℝ) * (2 * (1 - θ)))) := by
  exact ⟨partStar1, partStar2, partStar3, partStar4⟩
