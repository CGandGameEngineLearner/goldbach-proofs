import Mathlib

theorem Conjectures.Goldbach.RoughS0ChenTwoParamWeightAndEulerTailCore : (by
  classical
  exact
    (∀ (z z2 y X n : ℕ),
      2 ≤ z → z ≤ z2 → z ≤ y → z2 ^ 2 < n → n ≤ X → X < z * z2 ^ 3 →
      Squarefree n → (∀ p ∈ n.primeFactors, z ≤ p) →
      let P := n.primeFactors
      let sLow : ℝ := ((P.filter (fun p => p < z2)).card : ℝ)
      let w2 : ℝ := if h2 : P.card = 2 then
        let q1 := P.min' (Finset.card_pos.mp (by omega))
        if y < q1 then (if q1 < z2 then (1 / 2 : ℝ) else 1) else 0
        else 0
      let w3 : ℝ := if h3 : P.card = 3 then
        if 2 ≤ (P.filter (fun p => p < z2)).card then 0
        else if (P.filter (fun p => p < z2)).card = 1 then (1 / 2 : ℝ) else 1
        else 0
      let W : ℝ := (1 - (1 / 2 : ℝ) * sLow) - w2 - w3
      (n.Prime → W = 1) ∧
      (P.card = 2 → (∀ p ∈ P, p ≤ y → (1 / 2 : ℝ) ≤ W) ∧
        ((∀ p ∈ P, y < p) → W = 0)) ∧
      (P.card = 3 → W ≤ 0) ∧
      (4 ≤ P.card → W ≤ 0)) ∧
    (∀ (ε β X q1 q2 : ℝ),
      0 < ε → 0 < β → β < 1 → 1 < X → 0 < q1 → 0 < q2 →
      ε * X ≤ q1 * q2 → q1 ≤ X ^ β →
      ε * X ^ (1 - β) ≤ q2 ∧ q1 ≤ (q2 / ε) ^ (β / (1 - β))) ∧
    (∀ (t : ℝ),
      let thKS : ℝ := 7 / 32
      let th1 : ℝ := min ((1 + t) / 2) (min ((1 - (3 / 2 - 2 * thKS) * t) / (1 + thKS)) (1 - (thKS + 3 * t) / 2))
      (2 * t < th1 ↔ t < 57 / 224)) ∧
    (∀ (N : ℕ) (Q σ : ℝ),
      1 ≤ N → 1 ≤ Q → 0 < σ →
      ∑ p ∈ N.primeFactors.filter (fun p => Q < (p : ℝ)),
        Real.log (p : ℝ) / (p : ℝ) ^ σ ≤ Real.log (N : ℝ) / Q ^ σ)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z z2 y X n hz hzz2 hzy hz2n hnX hX hsf hzmin P sLow w2 w3 W
    have hprod : ∏ p ∈ P, p = n := Nat.prod_primeFactors_of_squarefree hsf
    have hlow_le_one : P.card = 2 → (P.filter (fun p => p < z2)).card ≤ 1 := by
      intro h2
      by_contra hgt
      have hge : 2 ≤ (P.filter (fun p => p < z2)).card := by omega
      have heq : P.filter (fun p => p < z2) = P :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      rcases Finset.card_eq_two.mp h2 with ⟨p1, p2, hne, hPeq⟩
      have hp1 : p1 < z2 := by
        have : p1 ∈ P.filter (fun p => p < z2) := by rw [heq, hPeq]; simp
        exact (Finset.mem_filter.mp this).2
      have hp2 : p2 < z2 := by
        have : p2 ∈ P.filter (fun p => p < z2) := by rw [heq, hPeq]; simp
        exact (Finset.mem_filter.mp this).2
      have hn_eq : n = p1 * p2 := by
        rw [← hprod, hPeq, Finset.prod_pair hne]
      nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hpr
      have hPeq : P = {n} := hpr.primeFactors
      have hnotlt : ¬ n < z2 := by nlinarith
      have hfilt : P.filter (fun p => p < z2) = ∅ := by
        rw [hPeq, Finset.filter_singleton]
        simp [hnotlt]
      have hcard1 : P.card = 1 := by rw [hPeq, Finset.card_singleton]
      simp [W, w2, w3, sLow, hcard1, hfilt]
    · intro h2
      have hw3 : w3 = 0 := by simp [w3, h2]
      have hcard_le : (P.filter (fun p => p < z2)).card ≤ 1 := hlow_le_one h2
      set q1 := P.min' (Finset.card_pos.mp (by omega))
      have hq1_mem : q1 ∈ P := Finset.min'_mem P _
      have hw2_eq : w2 = if y < q1 then (if q1 < z2 then (1 / 2 : ℝ) else 1) else 0 := by
        simp [w2, h2, q1]
      refine ⟨?_, ?_⟩
      · intro p hp hpy
        have hq1_le : q1 ≤ y := le_trans (Finset.min'_le P p hp) hpy
        have hw2_0 : w2 = 0 := by simp [hw2_eq, not_lt.mpr hq1_le]
        have hsLow_le : sLow ≤ 1 := by
          dsimp [sLow]; exact_mod_cast hcard_le
        dsimp [W]
        linarith
      · intro hall
        have hq1_gt : y < q1 := hall q1 hq1_mem
        by_cases hq1_lt : q1 < z2
        · have hmem : q1 ∈ P.filter (fun p => p < z2) := Finset.mem_filter.mpr ⟨hq1_mem, hq1_lt⟩
          have hcard_ge : 1 ≤ (P.filter (fun p => p < z2)).card := Finset.one_le_card.mpr ⟨q1, hmem⟩
          have hcard_eq : (P.filter (fun p => p < z2)).card = 1 := by omega
          have hsLow_eq : sLow = 1 := by simp [sLow, hcard_eq]
          have hw2_half : w2 = 1 / 2 := by simp [hw2_eq, hq1_gt, hq1_lt]
          dsimp [W]; rw [hsLow_eq, hw2_half, hw3]; norm_num
        · have hfilt : P.filter (fun p => p < z2) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro p hp
            have := Finset.min'_le P p hp
            omega
          have hsLow_eq : sLow = 0 := by simp [sLow, hfilt]
          have hw2_one : w2 = 1 := by simp [hw2_eq, hq1_gt, hq1_lt]
          dsimp [W]; rw [hsLow_eq, hw2_one, hw3]; norm_num
    · intro h3
      have hw2 : w2 = 0 := by simp [w2, h3]
      set k := (P.filter (fun p => p < z2)).card
      have hsLow_eq : sLow = (k : ℝ) := rfl
      have hw3_eq : w3 = if 2 ≤ k then 0 else if k = 1 then (1 / 2 : ℝ) else 1 := by
        simp [w3, h3, k]
      dsimp [W]
      rw [hw2, hsLow_eq, hw3_eq]
      by_cases hk2 : 2 ≤ k
      · simp only [hk2, ↓reduceIte]
        have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      · simp only [hk2, ↓reduceIte]
        by_cases hk1 : k = 1
        · simp only [hk1, ↓reduceIte]; norm_num
        · simp only [hk1, ↓reduceIte]
          have hk0 : k = 0 := by omega
          rw [hk0]; norm_num
    · intro h4
      have hw2 : w2 = 0 := by simp [w2]; omega
      have hw3 : w3 = 0 := by simp [w3]; omega
      have hge2 : 2 ≤ (P.filter (fun p => p < z2)).card := by
        by_contra hlt
        set Plo := P.filter (fun p => p < z2)
        set Phi := P.filter (fun p => ¬ p < z2)
        have hcard_sum : Plo.card + Phi.card = P.card :=
          Finset.card_filter_add_card_filter_not (s := P) (p := fun p => p < z2)
        have hprod_split : (∏ p ∈ Plo, p) * (∏ p ∈ Phi, p) = n := by
          rw [← hprod]
          exact Finset.prod_filter_mul_prod_filter_not P (fun p => p < z2) (fun p => p)
        have hlo_ge : z ^ Plo.card ≤ ∏ p ∈ Plo, p := by
          calc z ^ Plo.card = ∏ _p ∈ Plo, z := by simp
            _ ≤ ∏ p ∈ Plo, p := Finset.prod_le_prod'
                (fun p hp => hzmin p (Finset.mem_filter.mp hp).1)
        have hhi_ge : z2 ^ Phi.card ≤ ∏ p ∈ Phi, p := by
          calc z2 ^ Phi.card = ∏ _p ∈ Phi, z2 := by simp
            _ ≤ ∏ p ∈ Phi, p := Finset.prod_le_prod'
                (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega)
        have hmul_ge : z ^ Plo.card * z2 ^ Phi.card ≤ n := by
          rw [← hprod_split]
          exact Nat.mul_le_mul hlo_ge hhi_ge
        have hbound : z * z2 ^ 3 ≤ z ^ Plo.card * z2 ^ Phi.card := by
          by_cases h0 : Plo.card = 0
          · have hhi4 : 4 ≤ Phi.card := by omega
            have hz2pos : 1 ≤ z2 := by omega
            have : z2 ^ 4 ≤ z2 ^ Phi.card := Nat.pow_le_pow_right hz2pos hhi4
            calc z * z2 ^ 3 ≤ z2 * z2 ^ 3 := Nat.mul_le_mul_right _ hzz2
              _ = z2 ^ 4 := by ring
              _ ≤ z2 ^ Phi.card := this
              _ = z ^ Plo.card * z2 ^ Phi.card := by rw [h0]; simp
          · have h1 : Plo.card = 1 := by omega
            have hhi3 : 3 ≤ Phi.card := by omega
            have hz2pos : 1 ≤ z2 := by omega
            calc z * z2 ^ 3 ≤ z * z2 ^ Phi.card :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hz2pos hhi3)
              _ = z ^ Plo.card * z2 ^ Phi.card := by rw [h1]; simp
        omega
      have hsLow_ge : (2 : ℝ) ≤ sLow := by
        dsimp [sLow]; exact_mod_cast hge2
      linarith [show W = (1 - (1 / 2 : ℝ) * sLow) - w2 - w3 from rfl]
  · intro ε β X q1 q2 hε hβ hβ1 hX hq1 hq2 hmul hq1le
    have hXpos : 0 < X := by linarith
    have h1β : 0 < 1 - β := by linarith
    have hXsplit : X = X ^ β * X ^ (1 - β) := by
      rw [← Real.rpow_add hXpos]; simp
    have h1 : ε * X ^ (1 - β) ≤ q2 := by
      have hpow : 0 < X ^ β := Real.rpow_pos_of_pos hXpos β
      have : ε * (X ^ β * X ^ (1 - β)) ≤ X ^ β * q2 := by
        calc ε * (X ^ β * X ^ (1 - β)) = ε * X := by rw [← hXsplit]
          _ ≤ q1 * q2 := hmul
          _ ≤ X ^ β * q2 := mul_le_mul_of_nonneg_right hq1le hq2.le
      nlinarith
    refine ⟨h1, ?_⟩
    have h2 : X ^ (1 - β) ≤ q2 / ε := (le_div_iff₀ hε).mpr (by linarith)
    calc q1 ≤ X ^ β := hq1le
      _ = (X ^ (1 - β)) ^ (β / (1 - β)) := by
          rw [← Real.rpow_mul hXpos.le]
          congr 1; field_simp
      _ ≤ (q2 / ε) ^ (β / (1 - β)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _) h2 (div_nonneg hβ.le h1β.le)
  · intro t thKS th1
    simp only [thKS, th1, lt_min_iff]
    constructor
    · rintro ⟨_, _, h3⟩; linarith
    · intro h
      refine ⟨by linarith, ?_, by linarith⟩
      rw [lt_div_iff₀ (by norm_num)]
      linarith
  · intro N Q σ hN hQ hσ
    have hQpos : 0 < Q := by linarith
    have hQpow : 0 < Q ^ σ := Real.rpow_pos_of_pos hQpos σ
    have hstep : ∀ p ∈ N.primeFactors.filter (fun p => Q < (p : ℝ)),
        Real.log (p : ℝ) / (p : ℝ) ^ σ ≤ Real.log (p : ℝ) / Q ^ σ := by
      intro p hp
      have hQp : Q < (p : ℝ) := (Finset.mem_filter.mp hp).2
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := le_trans hQ hQp.le
      exact div_le_div_of_nonneg_left (Real.log_nonneg hp1) hQpow
        (Real.rpow_le_rpow hQpos.le hQp.le hσ.le)
    calc ∑ p ∈ N.primeFactors.filter (fun p => Q < (p : ℝ)), Real.log (p : ℝ) / (p : ℝ) ^ σ
        ≤ ∑ p ∈ N.primeFactors.filter (fun p => Q < (p : ℝ)), Real.log (p : ℝ) / Q ^ σ :=
          Finset.sum_le_sum hstep
      _ = (∑ p ∈ N.primeFactors.filter (fun p => Q < (p : ℝ)), Real.log (p : ℝ)) / Q ^ σ := by
          rw [← Finset.sum_div]
      _ ≤ (∑ p ∈ N.primeFactors, Real.log (p : ℝ)) / Q ^ σ := by
          refine div_le_div_of_nonneg_right ?_ hQpow.le
          have hset : (do let a ← N.primeFactors; pure (a : ℝ) : Finset ℝ) =
              N.primeFactors.image (Nat.cast : ℕ → ℝ) := by
            ext x; simp
          rw [Finset.sum_filter, hset, Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective h)]
          refine Finset.sum_le_sum fun p hp => ?_
          split_ifs
          · exact le_rfl
          · exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).one_le)
      _ = Real.log (∏ p ∈ N.primeFactors, (p : ℝ)) / Q ^ σ := by
          congr 1
          symm
          exact Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
      _ ≤ Real.log (N : ℝ) / Q ^ σ := by
          refine div_le_div_of_nonneg_right ?_ hQpow.le
          have hpos : (0 : ℝ) < ∏ p ∈ N.primeFactors, (p : ℝ) :=
            Finset.prod_pos (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
          have hdvd : ∏ p ∈ N.primeFactors, p ∣ N := Nat.prod_primeFactors_dvd N
          have hle : (∏ p ∈ N.primeFactors, p : ℕ) ≤ N := Nat.le_of_dvd hN hdvd
          exact Real.log_le_log hpos (by rw [← Nat.cast_prod]; exact_mod_cast hle)
